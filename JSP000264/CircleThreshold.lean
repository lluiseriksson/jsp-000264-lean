import JSP000264.CircleMethod

open Filter Set Finset Nat Real
open scoped Real Nat

namespace JSP000264

/-! ### Elementary `exp` / `log` polynomial dominance (zero `rpow`, zero `IsLittleO`) -/

/-- For `v ≥ 0` and any `k : ℕ`, `v ^ k / k! ≤ Real.exp v`. -/
lemma pow_div_factorial_le_exp {v : ℝ} (hv : 0 ≤ v) (k : ℕ) :
    v ^ k / (k.factorial : ℝ) ≤ Real.exp v := by
  have hsum := Real.sum_le_exp_of_nonneg hv (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  exact le_trans (Finset.single_le_sum (f := fun i => v ^ i / (i.factorial : ℝ))
    (fun i _ => by positivity) hmem) hsum

/-- For `x ≥ 1` and any `k : ℕ`, `(Real.log x) ^ k ≤ k! * x`. -/
lemma log_pow_le_factorial_mul {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    (Real.log x) ^ k ≤ (k.factorial : ℝ) * x := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := pow_div_factorial_le_exp hlog_nn k
  rw [Real.exp_log (by linarith)] at h1
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact (div_le_iff₀ hfac_pos).mp h1 |>.trans (by rw [mul_comm])

/-- If `a^k ≤ b^k` for `a, b ≥ 0` and `0 < k`, then `a ≤ b`. -/
lemma le_of_pow_le_pow_real {a b : ℝ} {k : ℕ} (hk : 0 < k) (hb : 0 ≤ b)
    (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hstrict : b ^ k < a ^ k := pow_lt_pow_left₀ hlt hb hk.ne'
  linarith

/-- Lower bound `u ≤ 4 * (Nat.sqrt u)^2` for `u ≥ 4`. -/
lemma le_four_mul_sqrt_sq {u : ℕ} (hu : 4 ≤ u) : u ≤ 4 * (Nat.sqrt u) ^ 2 := by
  have hlt : u < (Nat.sqrt u + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt u
  have hsq_pos : 1 ≤ Nat.sqrt u := Nat.le_sqrt.mpr (by omega)
  have h1 : (Nat.sqrt u + 1) ^ 2 ≤ 4 * (Nat.sqrt u) ^ 2 := by nlinarith
  omega

/-- Iterated 8th root `r8 u = sqrt(sqrt(sqrt u))` satisfies `u ≤ 256 * (r8 u)^8` when `1 ≤ r8 u`. -/
lemma le_256_mul_r8_pow8 {u : ℕ} (hr8 : 1 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt u))) :
    u ≤ 256 * (Nat.sqrt (Nat.sqrt (Nat.sqrt u))) ^ 8 := by
  set a := Nat.sqrt u
  set b := Nat.sqrt a
  set c := Nat.sqrt b
  have hc : 1 ≤ c := hr8
  have hb : b < (c + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt b
  have ha : a < (b + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt a
  have hu : u < (a + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt u
  have hb_le : b + 1 ≤ (c + 1) ^ 2 := hb
  have ha_le : a + 1 ≤ (c + 1) ^ 4 :=
    le_trans ha (le_trans (Nat.pow_le_pow_left hb_le 2) (by ring_nf; exact le_rfl))
  have hu_le : u ≤ (c + 1) ^ 8 :=
    le_trans hu.le (le_trans (Nat.pow_le_pow_left ha_le 2) (by ring_nf; exact le_rfl))
  have hc2 : c + 1 ≤ 2 * c := by omega
  calc u ≤ (c + 1) ^ 8 := hu_le
    _ ≤ (2 * c) ^ 8 := Nat.pow_le_pow_left hc2 8
    _ = 256 * c ^ 8 := by ring

/-- Monotonicity of `r8`: if `m ^ 8 ≤ u`, then `m ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt u))`. -/
lemma le_r8_of_pow8_le {m u : ℕ} (h : m ^ 8 ≤ u) :
    m ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt u)) := by
  have h1 : m ^ 4 ≤ Nat.sqrt u := Nat.le_sqrt.mpr (by
    calc m ^ 4 * m ^ 4 = m ^ 8 := by ring
      _ ≤ u := h)
  have h2 : m ^ 2 ≤ Nat.sqrt (Nat.sqrt u) := Nat.le_sqrt.mpr (by
    calc m ^ 2 * m ^ 2 = m ^ 4 := by ring
      _ ≤ Nat.sqrt u := h1)
  exact Nat.le_sqrt.mpr (by
    calc m * m = m ^ 2 := by ring
      _ ≤ Nat.sqrt (Nat.sqrt u) := h2)

namespace CircleMethodData

/-- Sum of scales up to `i`: when `x (j + 1) = 2 * x j`, `∑_{j ≤ i} x j ≤ 2 * x i`. -/
lemma sum_x_le_two_mul (C : CircleMethodData)
    (hx_dbl : ∀ i : Fin C.s, ∀ hi : i.1 + 1 < C.s, C.x ⟨i.1 + 1, hi⟩ = 2 * C.x i)
    (i : Fin C.s) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin C.s => j.1 ≤ i.1), C.x j ≤ 2 * C.x i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    have hfilt : Finset.univ.filter (fun j : Fin C.s => j.1 ≤ 0) = {⟨0, hk⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton]; omega
  | succ k ih =>
    have hk' : k < C.s := Nat.lt_of_succ_lt hk
    have hfilt : Finset.univ.filter (fun j : Fin C.s => j.1 ≤ k + 1) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin C.s => j.1 ≤ k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k + 1, hk⟩ : Fin C.s) ∉ Finset.univ.filter (fun j : Fin C.s => j.1 ≤ k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, Finset.sum_insert hnot]
    have hprev := ih hk'
    have hstep := hx_dbl ⟨k, hk'⟩ hk
    dsimp only at hprev hstep ⊢
    omega

/-- Upper bound `R i ≤ (2 * x i) ^ (2 * e * x i)` when `x (j + 1) = 2 * x j`. -/
lemma R_le_pow (C : CircleMethodData)
    (hx_dbl : ∀ i : Fin C.s, ∀ hi : i.1 + 1 < C.s, C.x ⟨i.1 + 1, hi⟩ = 2 * C.x i)
    (i : Fin C.s) :
    C.R i ≤ (2 * C.x i) ^ (2 * C.e * C.x i) := by
  unfold R QLe
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun j : Fin C.s => j.1 ≤ i.1))) C.Q := by
    intro a _ b _ hne; exact C.Q_disjoint hne
  rw [Finset.prod_biUnion hdisj]
  have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin C.s => j.1 ≤ i.1),
      ∏ q ∈ C.Q j, q ≤ ((2 * C.x i) ^ C.e) ^ C.x j := by
    intro j hj
    have hji : j.1 ≤ i.1 := (Finset.mem_filter.mp hj).2
    have hle1 : ∏ q ∈ C.Q j, q ≤ ∏ _q ∈ C.Q j, (2 * C.x i) ^ C.e := by
      refine Finset.prod_le_prod fun q hq => ?_
      have hlt := (C.hQ_mem j q hq).2
      exact le_trans hlt.le (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (C.x_mono hji)) C.e)
    rw [Finset.prod_const] at hle1
    rcases eq_or_ne (2 * C.x i) 0 with h0 | h0
    · have : C.x i = 0 := by omega
      have hxj : C.x j = 0 := by have := C.x_mono hji; omega
      have hQj : (C.Q j).card = 0 := by have := C.hQ_card_ub j; omega
      have hQe : C.Q j = ∅ := Finset.card_eq_zero.mp hQj
      rw [hQe, Finset.prod_empty, hxj, pow_zero]
    · exact le_trans hle1 (Nat.pow_le_pow_right (pow_pos (Nat.pos_of_ne_zero h0) _) (C.hQ_card_ub j))
  calc ∏ j ∈ Finset.univ.filter (fun j : Fin C.s => j.1 ≤ i.1), ∏ q ∈ C.Q j, q
      ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin C.s => j.1 ≤ i.1), ((2 * C.x i) ^ C.e) ^ C.x j :=
        Finset.prod_le_prod h1
    _ = ((2 * C.x i) ^ C.e) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin C.s => j.1 ≤ i.1), C.x j) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = (2 * C.x i) ^ (C.e * ∑ j ∈ Finset.univ.filter (fun j : Fin C.s => j.1 ≤ i.1), C.x j) := by
        rw [← pow_mul]
    _ ≤ (2 * C.x i) ^ (2 * C.e * C.x i) := by
        rcases eq_or_ne (2 * C.x i) 0 with h0 | h0
        · have hxi0 : C.x i = 0 := by omega
          have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin C.s => j.1 ≤ i.1), C.x j = 0 := by
            have := C.sum_x_le_two_mul hx_dbl i; omega
          rw [hsum0, mul_zero, hxi0, mul_zero, mul_zero, pow_zero]
        · refine Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) ?_
          have hsum := C.sum_x_le_two_mul hx_dbl i
          calc C.e * ∑ j ∈ Finset.univ.filter (fun j : Fin C.s => j.1 ≤ i.1), C.x j
              ≤ C.e * (2 * C.x i) := Nat.mul_le_mul_left C.e hsum
            _ = 2 * C.e * C.x i := by ring

/-- Upper bound `m ≤ (y0 ^ 2)! * R iLast` when every `b ∈ B` divides `(y0 ^ 2)!`. -/
lemma m_le_fact_mul_R (C : CircleMethodData)
    (hB_dvd : ∀ b ∈ C.B, b ∣ (C.y0 ^ 2).factorial) :
    C.m ≤ (C.y0 ^ 2).factorial * C.R C.iLast := by
  have hdvd : C.m ∣ (C.y0 ^ 2).factorial * C.R C.iLast := by
    rw [← C.hm_eq_lcm]
    intro d hd
    rcases (C.hD_eq d).mp hd with ⟨_, b, hb, S, hS, rfl⟩
    have hQAll_eq : C.QAll = C.QLe C.iLast := by
      ext q; simp only [QAll, QLe, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨j, hqj⟩ => ⟨j, Nat.le_sub_one_of_lt j.2, hqj⟩, fun ⟨j, _, hqj⟩ => ⟨j, hqj⟩⟩
    have hS_dvd : (∏ q ∈ S, q) ∣ C.R C.iLast :=
      Finset.prod_dvd_prod_of_subset _ _ id (hQAll_eq ▸ hS)
    exact mul_dvd_mul (hB_dvd b hb) hS_dvd
  have hpos : 0 < (C.y0 ^ 2).factorial * C.R C.iLast := by
    refine Nat.mul_pos (Nat.factorial_pos _) ?_
    unfold R
    refine Finset.prod_pos fun q hq => ?_
    rw [QLe, Finset.mem_biUnion] at hq
    rcases hq with ⟨j, _, hqj⟩
    by_cases hxj : 0 < C.x j
    · exact lt_of_lt_of_le (pow_pos hxj _) (C.hQ_mem j q hqj).1
    · have hxj0 : C.x j = 0 := by omega
      have hlt := (C.hQ_mem j q hqj).2
      rw [hxj0, mul_zero, zero_pow (by have := C.he; omega)] at hlt
      omega
  exact Nat.le_of_dvd hpos hdvd

/-- Log upper bound on `m`: `Real.log (C.m : ℝ) ≤ 2 * (C.x C.iLast : ℝ) ^ (4 * C.e)` when `16 * C.e + 16 ≤ C.x C.iLast`. -/
lemma log_m_le (C : CircleMethodData)
    (hx_dbl : ∀ i : Fin C.s, ∀ hi : i.1 + 1 < C.s, C.x ⟨i.1 + 1, hi⟩ = 2 * C.x i)
    (hB_dvd : ∀ b ∈ C.B, b ∣ (C.y0 ^ 2).factorial)
    (hx0_ge : 4096 ≤ C.x0) (h16e : 16 * C.e + 16 ≤ C.x C.iLast) :
    Real.log (C.m : ℝ) ≤ 2 * (C.x C.iLast : ℝ) ^ (4 * C.e) := by
  have hu4096 : 4096 ≤ C.x C.iLast := le_trans hx0_ge (C.x_mono (Nat.zero_le _))
  have hm_le := C.m_le_fact_mul_R hB_dvd
  have hm_pos_r : (0 : ℝ) < (C.m : ℝ) := Nat.cast_pos.mpr C.hm_pos
  have hfact_le : (C.y0 ^ 2).factorial ≤ (C.y0 ^ 2) ^ (C.y0 ^ 2) := Nat.factorial_le_pow _
  have hR_le := C.R_le_pow hx_dbl C.iLast
  have hm_le2 : (C.m : ℝ) ≤ ((C.y0 ^ 2 : ℕ) : ℝ) ^ (C.y0 ^ 2) *
      (2 * (C.x C.iLast : ℝ)) ^ (2 * C.e * C.x C.iLast) := by
    exact_mod_cast le_trans hm_le (Nat.mul_le_mul hfact_le hR_le)
  have hy0_pos : (0 : ℝ) < ((C.y0 ^ 2 : ℕ) : ℝ) := by
    have h1 : 0 < C.y0 := by
      have : 0 < C.x0 := by omega
      exact pow_pos this C.e
    positivity
  have h1 := Real.log_le_log hm_pos_r hm_le2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
  have hlog1 : Real.log ((C.y0 ^ 2 : ℕ) : ℝ) ≤ ((C.y0 ^ 2 : ℕ) : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hy0_pos]
  have hlog2 : Real.log (2 * (C.x C.iLast : ℝ)) ≤ 2 * (C.x C.iLast : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (C.x C.iLast : ℝ))]
  have hp1 : ((C.y0 ^ 2 : ℕ) : ℝ) * Real.log ((C.y0 ^ 2 : ℕ) : ℝ) ≤ (C.x C.iLast : ℝ) ^ (4 * C.e) := by
    have hle_y : (C.y0 : ℝ) ≤ (C.y C.iLast : ℝ) := by exact_mod_cast C.y_mono (Nat.zero_le _)
    calc ((C.y0 ^ 2 : ℕ) : ℝ) * Real.log ((C.y0 ^ 2 : ℕ) : ℝ)
        ≤ ((C.y0 ^ 2 : ℕ) : ℝ) * ((C.y0 ^ 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hlog1 hy0_pos.le
      _ = (C.y0 : ℝ) ^ 4 := by push_cast; ring
      _ ≤ (C.y C.iLast : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle_y 4
      _ = (C.x C.iLast : ℝ) ^ (4 * C.e) := by unfold y; push_cast; rw [← pow_mul, mul_comm]
  have hp2 : ((2 * C.e * C.x C.iLast : ℕ) : ℝ) * Real.log (2 * (C.x C.iLast : ℝ)) ≤
      (C.x C.iLast : ℝ) ^ (4 * C.e) := by
    have h4e_le : 4 * (C.e : ℝ) ≤ (C.x C.iLast : ℝ) := by exact_mod_cast (by omega : 4 * C.e ≤ C.x C.iLast)
    have hpow3 : (C.x C.iLast : ℝ) ^ 3 ≤ (C.x C.iLast : ℝ) ^ (4 * C.e) :=
      pow_le_pow_right₀ (by norm_cast; omega) (by have := C.he; omega)
    calc ((2 * C.e * C.x C.iLast : ℕ) : ℝ) * Real.log (2 * (C.x C.iLast : ℝ))
        ≤ ((2 * C.e * C.x C.iLast : ℕ) : ℝ) * (2 * (C.x C.iLast : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      _ = (4 * (C.e : ℝ)) * (C.x C.iLast : ℝ) ^ 2 := by push_cast; ring
      _ ≤ (C.x C.iLast : ℝ) * (C.x C.iLast : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h4e_le (by positivity)
      _ = (C.x C.iLast : ℝ) ^ 3 := by ring
      _ ≤ (C.x C.iLast : ℝ) ^ (4 * C.e) := hpow3
  linarith

/-- Exponential cardinality lower bound `2 ^ (Q iLast).card - 1 ≤ D.card`. -/
lemma two_pow_card_Q_sub_one_le_card_D (C : CircleMethodData) (hx0 : 2 ≤ C.x0) :
    2 ^ (C.Q C.iLast).card - 1 ≤ C.D.card := by
  let Pne := (C.Q C.iLast).powerset.erase ∅
  have hQi_sub : C.Q C.iLast ⊆ C.QAll := fun q hq =>
    Finset.mem_biUnion.mpr ⟨C.iLast, Finset.mem_univ _, hq⟩
  have himg_sub : Pne.image (fun S => ∏ q ∈ S, q) ⊆ C.D := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨S, hS, rfl⟩
    have ⟨hne, hpow⟩ := Finset.mem_erase.mp hS
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hSsub := Finset.mem_powerset.mp hpow
    simpa using C.mul_prod_mem_D hx0 C.h1_mem_B (Finset.Subset.trans hSsub hQi_sub) hSne
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) (Pne : Set (Finset ℕ)) := by
    refine Set.InjOn.mono ?_ (prod_coprime_inj (fun q hq => C.QAll_gt_one hx0 hq)
      (fun q1 hq1 q2 hq2 hne => C.QAll_coprime hq1 hq2 hne))
    intro S hS
    exact Finset.mem_powerset.mpr (Finset.Subset.trans
      (Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2) hQi_sub)
  have hcard1 : Pne.card = 2 ^ (C.Q C.iLast).card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
  rw [← hcard1, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card himg_sub

end CircleMethodData

/-! ### Modular Threshold Helpers (small context per lemma for fast compilation) -/

private lemma threshold_range2 (e : ℕ) (he : 2 ≤ e) (c_min : ℝ) (hc : 0 < c_min) :
    ∃ X : ℕ, 4096 ≤ X ∧ ∀ (C : CircleMethodData), C.e = e → X ≤ C.x0 → c_min ≤ C.cAlpha →
      12000 < C.r8 ∧
      (C.y0 : ℝ) *
        Real.exp (-(C.cAlpha * ((C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ))))) ≤ 1 / 8 := by
  let k2 : ℕ := 8 * e + 1
  let A2 : ℝ := c_min / (40 * (4 : ℝ) ^ e)
  have hA2_pos : 0 < A2 := by positivity
  let R8_req : ℕ := max (max 12001 (362880 * 256))
    (Nat.ceil (8 * (256 : ℝ) ^ e * (k2.factorial : ℝ) / A2 ^ k2) + 1)
  refine ⟨max 4096 (R8_req ^ 8), le_max_left _ _, ?_⟩
  intro C hCe hx0_ge hcAlpha_ge
  subst hCe
  have hx0_4096 : 4096 ≤ C.x0 := le_trans (le_max_left _ _) hx0_ge
  have hr8_ge : R8_req ≤ C.r8 := le_r8_of_pow8_le (le_trans (le_max_right _ _) hx0_ge)
  have hr8_12001 : 12001 ≤ C.r8 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr8_ge
  refine ⟨by omega, ?_⟩
  have hr8_ge1 : 1 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt C.x0)) := by
    change 1 ≤ C.r8; omega
  have hx0_le_r8 : C.x0 ≤ 256 * C.r8 ^ 8 := le_256_mul_r8_pow8 hr8_ge1
  have hr8_fact : Nat.factorial 9 * 256 ≤ C.r8 := by
    have h9 : Nat.factorial 9 = 362880 := by decide
    rw [h9]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr8_ge
  have hx0_ge1 : (1 : ℝ) ≤ (C.x0 : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 4096) hx0_4096
  have hx0_gt1 : (1 : ℝ) < (C.x0 : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 4096) hx0_4096
  have hlog_le_r8 : Real.log (C.x0 : ℝ) ≤ (C.r8 : ℝ) := by
    apply le_of_pow_le_pow_real (k := 9) (by norm_num) (Nat.cast_nonneg _)
    have h1 := log_pow_le_factorial_mul hx0_ge1 9
    have h2 : (C.x0 : ℝ) ≤ 256 * (C.r8 : ℝ) ^ 8 := by exact_mod_cast hx0_le_r8
    have h3 : ((Nat.factorial 9 : ℕ) : ℝ) * 256 ≤ (C.r8 : ℝ) := by exact_mod_cast hr8_fact
    calc (Real.log (C.x0 : ℝ)) ^ 9
        ≤ ((Nat.factorial 9 : ℕ) : ℝ) * (C.x0 : ℝ) := h1
      _ ≤ ((Nat.factorial 9 : ℕ) : ℝ) * (256 * (C.r8 : ℝ) ^ 8) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = (((Nat.factorial 9 : ℕ) : ℝ) * 256) * (C.r8 : ℝ) ^ 8 := by ring
      _ ≤ (C.r8 : ℝ) * (C.r8 : ℝ) ^ 8 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (C.r8 : ℝ) ^ 9 := by ring
  have hlog_pos : 0 < Real.log (C.x0 : ℝ) := Real.log_pos hx0_gt1
  have hr8_pos : (0 : ℝ) < (C.r8 : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 12001) hr8_12001
  have hexp_ge : A2 * (C.r8 : ℝ) ≤
      C.cAlpha * ((C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ))) := by
    have hdiv : (C.r8 : ℝ) / (40 * (4 : ℝ) ^ C.e) ≤
        (C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog_le_r8
        (by positivity : 0 ≤ (C.r8 : ℝ) * (40 * (4 : ℝ) ^ C.e))
      linarith
    calc A2 * (C.r8 : ℝ)
        = c_min * ((C.r8 : ℝ) / (40 * (4 : ℝ) ^ C.e)) := by dsimp only [A2]; ring
      _ ≤ C.cAlpha * ((C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ))) :=
          mul_le_mul hcAlpha_ge hdiv (by positivity) C.cAlpha_pos.le
  have hexp_le : Real.exp (-(C.cAlpha * ((C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ))))) ≤
      Real.exp (-(A2 * (C.r8 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  have hy0_le : (C.y0 : ℝ) ≤ (256 : ℝ) ^ C.e * (C.r8 : ℝ) ^ (8 * C.e) := by
    have h1 : C.y0 ≤ (256 * C.r8 ^ 8) ^ C.e := Nat.pow_le_pow_left hx0_le_r8 C.e
    calc (C.y0 : ℝ) ≤ ((256 * C.r8 ^ 8 : ℕ) : ℝ) ^ C.e := by exact_mod_cast h1
      _ = (256 : ℝ) ^ C.e * (C.r8 : ℝ) ^ (8 * C.e) := by
          push_cast; rw [mul_pow, ← pow_mul, mul_comm 8 C.e]
  have hexp_lb := pow_div_factorial_le_exp (by positivity : 0 ≤ A2 * (C.r8 : ℝ)) k2
  have hrec_le : Real.exp (-(A2 * (C.r8 : ℝ))) ≤ (k2.factorial : ℝ) / (A2 * (C.r8 : ℝ)) ^ k2 := by
    rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    have hfac_pos : (0 : ℝ) < (k2.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k2)
    have := (div_le_iff₀ hfac_pos).mp hexp_lb
    linarith
  have hr8_ceil : 8 * (256 : ℝ) ^ C.e * (k2.factorial : ℝ) / A2 ^ k2 ≤ (C.r8 : ℝ) := by
    have h1 : Nat.ceil (8 * (256 : ℝ) ^ C.e * (k2.factorial : ℝ) / A2 ^ k2) ≤ C.r8 :=
      le_trans (le_trans (Nat.le_succ _) (le_max_right _ _)) hr8_ge
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hA2_k2_ne : A2 ^ k2 ≠ 0 := pow_ne_zero _ hA2_pos.ne'
  have hr8_8e_ne : (C.r8 : ℝ) ^ (8 * C.e) ≠ 0 := pow_ne_zero _ hr8_pos.ne'
  calc (C.y0 : ℝ) * Real.exp (-(C.cAlpha * ((C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ)))))
      ≤ ((256 : ℝ) ^ C.e * (C.r8 : ℝ) ^ (8 * C.e)) * ((k2.factorial : ℝ) / (A2 * (C.r8 : ℝ)) ^ k2) :=
        mul_le_mul hy0_le (le_trans hexp_le hrec_le) (Real.exp_pos _).le (by positivity)
    _ = ((256 : ℝ) ^ C.e * (k2.factorial : ℝ) / A2 ^ k2) / (C.r8 : ℝ) := by
        dsimp only [k2]; rw [mul_pow, pow_succ (C.r8 : ℝ)]
        field_simp [hA2_pos.ne', hr8_pos.ne']
    _ ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hr8_pos (by norm_num)]
        have : 8 * (256 : ℝ) ^ C.e * (k2.factorial : ℝ) / A2 ^ k2 =
            ((256 : ℝ) ^ C.e * (k2.factorial : ℝ) / A2 ^ k2) * 8 := by ring
        linarith

private lemma threshold_range3 (e : ℕ) (he : 2 ≤ e) (c_min : ℝ) (hc : 0 < c_min) :
    ∃ X : ℕ, 4096 ≤ X ∧ ∀ (C : CircleMethodData), C.e = e → X ≤ C.x0 → c_min ≤ C.cAlpha →
      2 * (C.y0 : ℝ) ^ (C.t - 2) * Real.exp (-(C.cAlpha * (C.r2 : ℝ))) ≤ 1 / 8 := by
  let t : ℕ := 10 * e
  let k3 : ℕ := 2 * e * (t - 2) + 1
  let R2_req : ℕ := Nat.ceil (16 * (4 : ℝ) ^ (e * (t - 2)) * (k3.factorial : ℝ) / c_min ^ k3) + 1
  refine ⟨max 4096 (R2_req ^ 2), le_max_left _ _, ?_⟩
  intro C hCe hx0_ge hcAlpha_ge
  subst hCe
  have hx0_4096 : 4096 ≤ C.x0 := le_trans (le_max_left _ _) hx0_ge
  have hr2_ge : R2_req ≤ C.r2 := Nat.le_sqrt.mpr (by simpa [sq] using le_trans (le_max_right _ _) hx0_ge)
  have hr2_pos : (0 : ℝ) < (C.r2 : ℝ) := by
    have : 1 ≤ C.r2 := le_trans (Nat.le_add_left 1 _) hr2_ge
    exact_mod_cast this
  have hx0_le : C.x0 ≤ 4 * C.r2 ^ 2 := le_four_mul_sqrt_sq (by omega)
  have hy0_pow : (C.y0 : ℝ) ^ (C.t - 2) ≤ (4 : ℝ) ^ (C.e * (C.t - 2)) * (C.r2 : ℝ) ^ (2 * C.e * (C.t - 2)) := by
    have h1 : C.y0 ^ (C.t - 2) ≤ (4 * C.r2 ^ 2) ^ (C.e * (C.t - 2)) := by
      have hy0_eq : C.y0 = C.x0 ^ C.e := rfl
      rw [hy0_eq, ← pow_mul]
      exact Nat.pow_le_pow_left hx0_le _
    calc (C.y0 : ℝ) ^ (C.t - 2)
        ≤ ((4 * C.r2 ^ 2 : ℕ) : ℝ) ^ (C.e * (C.t - 2)) := by exact_mod_cast h1
      _ = (4 : ℝ) ^ (C.e * (C.t - 2)) * (C.r2 : ℝ) ^ (2 * C.e * (C.t - 2)) := by
          push_cast; rw [mul_pow, ← pow_mul, show 2 * (C.e * (C.t - 2)) = 2 * C.e * (C.t - 2) by ring]
  have hexp_le : Real.exp (-(C.cAlpha * (C.r2 : ℝ))) ≤ (k3.factorial : ℝ) / (c_min * (C.r2 : ℝ)) ^ k3 := by
    have h1 : Real.exp (-(C.cAlpha * (C.r2 : ℝ))) ≤ Real.exp (-(c_min * (C.r2 : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 := pow_div_factorial_le_exp (by positivity : 0 ≤ c_min * (C.r2 : ℝ)) k3
    have h3 : Real.exp (-(c_min * (C.r2 : ℝ))) ≤ (k3.factorial : ℝ) / (c_min * (C.r2 : ℝ)) ^ k3 := by
      rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      have hfac_pos : (0 : ℝ) < (k3.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k3)
      have := (div_le_iff₀ hfac_pos).mp h2
      linarith
    exact le_trans h1 h3
  have hr2_ceil : 16 * (4 : ℝ) ^ (C.e * (C.t - 2)) * (k3.factorial : ℝ) / c_min ^ k3 ≤ (C.r2 : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hr2_ge)
  calc 2 * (C.y0 : ℝ) ^ (C.t - 2) * Real.exp (-(C.cAlpha * (C.r2 : ℝ)))
      ≤ (2 * ((4 : ℝ) ^ (C.e * (C.t - 2)) * (C.r2 : ℝ) ^ (2 * C.e * (C.t - 2)))) *
          ((k3.factorial : ℝ) / (c_min * (C.r2 : ℝ)) ^ k3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hy0_pow (by norm_num)) hexp_le
          (Real.exp_pos _).le (by positivity)
    _ = (2 * (4 : ℝ) ^ (C.e * (C.t - 2)) * (k3.factorial : ℝ) / c_min ^ k3) / (C.r2 : ℝ) := by
        have hkeq : k3 = 2 * C.e * (C.t - 2) + 1 := rfl
        rw [hkeq, mul_pow, pow_succ (C.r2 : ℝ)]
        field_simp [hc.ne', hr2_pos.ne']
    _ ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hr2_pos (by norm_num)]
        have : 16 * (4 : ℝ) ^ (C.e * (C.t - 2)) * (k3.factorial : ℝ) / c_min ^ k3 =
            (2 * (4 : ℝ) ^ (C.e * (C.t - 2)) * (k3.factorial : ℝ) / c_min ^ k3) * 8 := by ring
        linarith

private lemma threshold_decay (e : ℕ) (he : 2 ≤ e) (c_min : ℝ) (hc : 0 < c_min) :
    ∃ X : ℕ, 4096 ≤ X ∧ ∀ (C : CircleMethodData), C.e = e → X ≤ C.x0 → c_min ≤ C.cAlpha →
      (∀ i : Fin C.s, 24 * C.t ≤ (C.Q i).card) ∧
      (∀ i : Fin C.s, (C.y i : ℝ) ^ 5 ≤
        C.cAlpha * ((((C.Q i).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ) / 2) /
          (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4)) ∧
      (∀ i : Fin C.s, (C.y i : ℝ) ^ 5 ≤
        C.cAlpha * ((((C.Q i).card : ℝ) / 8) ^ (C.t - 1) / ((C.t - 1).factorial : ℝ)) *
          (9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y i : ℝ) ^ 2))) ∧
      ((C.y C.iLast : ℝ) ^ 5 ≤
        C.cAlpha * ((((C.Q C.iLast).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ)) *
          (9 / (16 * (4 * (C.y C.iLast : ℝ)) ^ 2))) := by
  let t : ℕ := 10 * e
  let Ca : ℝ := c_min / (2 * (t.factorial : ℝ) * (20 : ℝ) ^ t * ((2 : ℝ) ^ e) ^ (2 * t))
  let Cc : ℝ := 9 * c_min / (16 * ((t - 1).factorial : ℝ) * (80 : ℝ) ^ (t - 1) * ((2 : ℝ) ^ e) ^ 2)
  let Ctop : ℝ := 9 * c_min / (256 * (t.factorial : ℝ) * (20 : ℝ) ^ t)
  have hCa_pos : 0 < Ca := by positivity
  have hCc_pos : 0 < Cc := by positivity
  have hCtop_pos : 0 < Ctop := by positivity
  let Cmin : ℝ := min Ca (min Cc Ctop)
  have hCmin_pos : 0 < Cmin := lt_min hCa_pos (lt_min hCc_pos hCtop_pos)
  let U_dec : ℕ := Nat.ceil (((20 * e).factorial : ℝ) / Cmin ^ 2) + 1
  let U_card : ℕ := 2 * (240 * t) ^ 2 + 1
  refine ⟨max 4096 (max U_dec U_card), le_max_left _ _, ?_⟩
  intro C hCe hx0_ge hcAlpha_ge
  subst hCe
  have hxi_4096 : ∀ i : Fin C.s, 4096 ≤ C.x i := fun i =>
    le_trans (le_trans (le_max_left _ _) hx0_ge) (C.x_mono (Nat.zero_le i.1))
  have hxi_dec : ∀ i : Fin C.s, U_dec ≤ C.x i := fun i =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx0_ge)) (C.x_mono (Nat.zero_le i.1))
  have hxi_card : ∀ i : Fin C.s, U_card ≤ C.x i := fun i =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx0_ge)) (C.x_mono (Nat.zero_le i.1))
  -- Shared `(log x_i)^t ≤ Cmin * (x_i)^e` lemma!
  have hlog_dec : ∀ i : Fin C.s, (Real.log (C.x i : ℝ)) ^ C.t ≤ Cmin * (C.x i : ℝ) ^ C.e := by
    intro i
    have hu := hxi_4096 i
    have hxi_pos : (0 : ℝ) < (C.x i : ℝ) := by positivity
    apply le_of_pow_le_pow_real (k := 2) (by omega) (by positivity)
    have h1 := log_pow_le_factorial_mul (x := (C.x i : ℝ)) (by exact_mod_cast (by omega : 1 ≤ C.x i)) (20 * C.e)
    have h2 : (((20 * C.e).factorial : ℕ) : ℝ) / Cmin ^ 2 ≤ (C.x i : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (hxi_dec i))
    have h3 : (((20 * C.e).factorial : ℕ) : ℝ) ≤ Cmin ^ 2 * (C.x i : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < Cmin ^ 2)).mp h2; linarith
    have h4 : (C.x i : ℝ) ^ 2 ≤ ((C.x i : ℝ) ^ C.e) ^ 2 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ C.x i)) (by omega)
    calc ((Real.log (C.x i : ℝ)) ^ C.t) ^ 2
        = (Real.log (C.x i : ℝ)) ^ (20 * C.e) := by rw [← pow_mul]; congr 1; unfold CircleMethodData.t; ring
      _ ≤ (((20 * C.e).factorial : ℕ) : ℝ) * (C.x i : ℝ) := h1
      _ ≤ (Cmin ^ 2 * (C.x i : ℝ)) * (C.x i : ℝ) := mul_le_mul_of_nonneg_right h3 hxi_pos.le
      _ = Cmin ^ 2 * (C.x i : ℝ) ^ 2 := by ring
      _ ≤ Cmin ^ 2 * ((C.x i : ℝ) ^ C.e) ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (Cmin * (C.x i : ℝ) ^ C.e) ^ 2 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `24 * C.t ≤ (C.Q i).card`
    intro i
    have hu := hxi_4096 i
    have hlog_pos : 0 < Real.log (C.x i : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.x i))
    have h1 : ((24 * C.t : ℕ) : ℝ) ≤ (C.x i : ℝ) / (10 * Real.log (C.x i : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      apply le_of_pow_le_pow_real (k := 2) (by omega) (Nat.cast_nonneg _)
      have hlog2 := log_pow_le_factorial_mul (x := (C.x i : ℝ)) (by exact_mod_cast (by omega : 1 ≤ C.x i)) 2
      have huc : (2 * (240 * (C.t : ℝ)) ^ 2) ≤ (C.x i : ℝ) := by
        have hnat : 2 * (240 * C.t) ^ 2 ≤ C.x i := by
          have := hxi_card i; dsimp only [U_card, t] at this; unfold CircleMethodData.t; omega
        exact_mod_cast hnat
      calc (((24 * C.t : ℕ) : ℝ) * (10 * Real.log (C.x i : ℝ))) ^ 2
          = (240 * (C.t : ℝ)) ^ 2 * (Real.log (C.x i : ℝ)) ^ 2 := by push_cast; ring
        _ ≤ (240 * (C.t : ℝ)) ^ 2 * (((Nat.factorial 2 : ℕ) : ℝ) * (C.x i : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = (2 * (240 * (C.t : ℝ)) ^ 2) * (C.x i : ℝ) := by norm_num; ring
        _ ≤ (C.x i : ℝ) * (C.x i : ℝ) := mul_le_mul_of_nonneg_right huc (Nat.cast_nonneg _)
        _ = (C.x i : ℝ) ^ 2 := by ring
    exact_mod_cast le_trans h1 (C.hQ_card_lb i)
  · -- `h_decay_a`
    intro i
    have hu := hxi_4096 i
    have hlog_pos : 0 < Real.log (C.x i : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.x i))
    have hxi_pos : (0 : ℝ) < (C.x i : ℝ) := by positivity
    have hy_pos : (0 : ℝ) < (C.y i : ℝ) := by unfold CircleMethodData.y; positivity
    have hQlb : (C.x i : ℝ) / (20 * Real.log (C.x i : ℝ)) ≤ ((C.Q i).card : ℝ) / 2 := by
      have h1 := C.hQ_card_lb i
      have hrew : (C.x i : ℝ) / (20 * Real.log (C.x i : ℝ)) =
          ((C.x i : ℝ) / (10 * Real.log (C.x i : ℝ))) / 2 := by ring
      linarith
    have hlog_ca : (Real.log (C.x i : ℝ)) ^ C.t ≤ Ca * (C.x i : ℝ) ^ C.e :=
      le_trans (hlog_dec i) (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hLHS : (C.y i : ℝ) ^ 5 ≤
        Ca * ((C.x i : ℝ) ^ C.t / ((Real.log (C.x i : ℝ)) ^ C.t * (C.y i : ℝ) ^ 4)) := by
      have hrew : (C.x i : ℝ) ^ C.t = (C.y i : ℝ) ^ 5 * (C.y i : ℝ) ^ 4 * (C.x i : ℝ) ^ C.e := by
        unfold CircleMethodData.y CircleMethodData.t
        push_cast; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      rw [hrew, mul_div_assoc', le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog_ca (by positivity : 0 ≤ (C.y i : ℝ) ^ 5 * (C.y i : ℝ) ^ 4)
      linarith
    have hRHS : Ca * ((C.x i : ℝ) ^ C.t / ((Real.log (C.x i : ℝ)) ^ C.t * (C.y i : ℝ) ^ 4)) ≤
        C.cAlpha * ((((C.Q i).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ) / 2) /
          (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4) := by
      have h1 : Ca * ((C.x i : ℝ) ^ C.t / ((Real.log (C.x i : ℝ)) ^ C.t * (C.y i : ℝ) ^ 4)) =
          c_min * ((((C.x i : ℝ) / (20 * Real.log (C.x i : ℝ))) ^ C.t) / (C.t.factorial : ℝ) / 2) /
            (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4) := by
        dsimp only [Ca, CircleMethodData.t, t]
        rw [div_pow, mul_pow]
        field_simp [hlog_pos.ne', hxi_pos.ne', hy_pos.ne']
      rw [h1]
      have hca_nn := C.cAlpha_pos.le
      gcongr
    exact le_trans hLHS hRHS
  · -- `h_decay_c`
    intro i
    have hu := hxi_4096 i
    have hlog_pos : 0 < Real.log (C.x i : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.x i))
    have hlog_ge1 : 1 ≤ Real.log (C.x i : ℝ) := by
      have h3 : (1 : ℝ) ≤ Real.log 3 := by
        have := Real.exp_one_lt_d9
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 3)
      exact le_trans h3 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ C.x i)))
    have hxi_pos : (0 : ℝ) < (C.x i : ℝ) := by positivity
    have hy_pos : (0 : ℝ) < (C.y i : ℝ) := by unfold CircleMethodData.y; positivity
    have hlog_cc : (Real.log (C.x i : ℝ)) ^ (C.t - 1) ≤ Cc * (C.x i : ℝ) ^ (3 * C.e - 1) := by
      have h1 : (Real.log (C.x i : ℝ)) ^ (C.t - 1) ≤ (Real.log (C.x i : ℝ)) ^ C.t :=
        pow_le_pow_right₀ hlog_ge1 (Nat.sub_le _ _)
      have h2 : (C.x i : ℝ) ^ C.e ≤ (C.x i : ℝ) ^ (3 * C.e - 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ C.x i)) (by omega)
      have hCc_le : Cmin ≤ Cc := le_trans (min_le_right _ _) (min_le_left _ _)
      exact le_trans h1 (le_trans (hlog_dec i)
        (mul_le_mul hCc_le h2 (by positivity) hCc_pos.le))
    have hQlb : (C.x i : ℝ) / (80 * Real.log (C.x i : ℝ)) ≤ ((C.Q i).card : ℝ) / 8 := by
      have h1 := C.hQ_card_lb i
      have hrew : (C.x i : ℝ) / (80 * Real.log (C.x i : ℝ)) =
          ((C.x i : ℝ) / (10 * Real.log (C.x i : ℝ))) / 8 := by ring
      linarith
    have hLHS : (C.y i : ℝ) ^ 5 ≤
        Cc * ((C.x i : ℝ) ^ (C.t - 1) / ((Real.log (C.x i : ℝ)) ^ (C.t - 1) * (C.y i : ℝ) ^ 2)) := by
      have hrew : (C.x i : ℝ) ^ (C.t - 1) = (C.y i : ℝ) ^ 5 * (C.y i : ℝ) ^ 2 * (C.x i : ℝ) ^ (3 * C.e - 1) := by
        unfold CircleMethodData.y CircleMethodData.t
        push_cast; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      rw [hrew, mul_div_assoc', le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog_cc (by positivity : 0 ≤ (C.y i : ℝ) ^ 5 * (C.y i : ℝ) ^ 2)
      linarith
    have hRHS : Cc * ((C.x i : ℝ) ^ (C.t - 1) / ((Real.log (C.x i : ℝ)) ^ (C.t - 1) * (C.y i : ℝ) ^ 2)) ≤
        C.cAlpha * ((((C.Q i).card : ℝ) / 8) ^ (C.t - 1) / ((C.t - 1).factorial : ℝ)) *
          (9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y i : ℝ) ^ 2)) := by
      have h1 : Cc * ((C.x i : ℝ) ^ (C.t - 1) / ((Real.log (C.x i : ℝ)) ^ (C.t - 1) * (C.y i : ℝ) ^ 2)) =
          c_min * ((((C.x i : ℝ) / (80 * Real.log (C.x i : ℝ))) ^ (C.t - 1)) / ((C.t - 1).factorial : ℝ)) *
            (9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y i : ℝ) ^ 2)) := by
        dsimp only [Cc, CircleMethodData.t, t]
        rw [div_pow, mul_pow]
        field_simp [hlog_pos.ne', hxi_pos.ne', hy_pos.ne']
      rw [h1]
      have hca_nn := C.cAlpha_pos.le
      gcongr
    exact le_trans hLHS hRHS
  · -- `h_decay_top`
    have hu := hxi_4096 C.iLast
    have hlog_pos : 0 < Real.log (C.x C.iLast : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.x C.iLast))
    have hxi_pos : (0 : ℝ) < (C.x C.iLast : ℝ) := by positivity
    have hy_pos : (0 : ℝ) < (C.y C.iLast : ℝ) := by unfold CircleMethodData.y; positivity
    have hlog_top : (Real.log (C.x C.iLast : ℝ)) ^ C.t ≤ Ctop * (C.x C.iLast : ℝ) ^ (3 * C.e) := by
      have h2 : (C.x C.iLast : ℝ) ^ C.e ≤ (C.x C.iLast : ℝ) ^ (3 * C.e) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ C.x C.iLast)) (by omega)
      have hCtop_le : Cmin ≤ Ctop := le_trans (min_le_right _ _) (min_le_right _ _)
      exact le_trans (hlog_dec C.iLast) (mul_le_mul hCtop_le h2 (by positivity) hCtop_pos.le)
    have hQlb : (C.x C.iLast : ℝ) / (20 * Real.log (C.x C.iLast : ℝ)) ≤ ((C.Q C.iLast).card : ℝ) / 2 := by
      have h1 := C.hQ_card_lb C.iLast
      have hrew : (C.x C.iLast : ℝ) / (20 * Real.log (C.x C.iLast : ℝ)) =
          ((C.x C.iLast : ℝ) / (10 * Real.log (C.x C.iLast : ℝ))) / 2 := by ring
      linarith
    have hLHS : (C.y C.iLast : ℝ) ^ 5 ≤
        Ctop * ((C.x C.iLast : ℝ) ^ C.t / ((Real.log (C.x C.iLast : ℝ)) ^ C.t * (C.y C.iLast : ℝ) ^ 2)) := by
      have hrew : (C.x C.iLast : ℝ) ^ C.t =
          (C.y C.iLast : ℝ) ^ 5 * (C.y C.iLast : ℝ) ^ 2 * (C.x C.iLast : ℝ) ^ (3 * C.e) := by
        unfold CircleMethodData.y CircleMethodData.t
        push_cast; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      rw [hrew, mul_div_assoc', le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog_top (by positivity : 0 ≤ (C.y C.iLast : ℝ) ^ 5 * (C.y C.iLast : ℝ) ^ 2)
      linarith
    have hRHS : Ctop * ((C.x C.iLast : ℝ) ^ C.t / ((Real.log (C.x C.iLast : ℝ)) ^ C.t * (C.y C.iLast : ℝ) ^ 2)) ≤
        C.cAlpha * ((((C.Q C.iLast).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ)) *
          (9 / (16 * (4 * (C.y C.iLast : ℝ)) ^ 2)) := by
      have h1 : Ctop * ((C.x C.iLast : ℝ) ^ C.t / ((Real.log (C.x C.iLast : ℝ)) ^ C.t * (C.y C.iLast : ℝ) ^ 2)) =
          c_min * ((((C.x C.iLast : ℝ) / (20 * Real.log (C.x C.iLast : ℝ))) ^ C.t) / (C.t.factorial : ℝ)) *
            (9 / (16 * (4 * (C.y C.iLast : ℝ)) ^ 2)) := by
        dsimp only [Ctop, CircleMethodData.t, t]
        rw [div_pow, mul_pow, mul_pow]
        field_simp [hlog_pos.ne', hxi_pos.ne', hy_pos.ne']
        ring
      rw [h1]
      have hca_nn := C.cAlpha_pos.le
      gcongr
    exact le_trans hLHS hRHS

private lemma threshold_overlap_and_sums (e : ℕ) (he : 2 ≤ e) :
    ∃ X : ℕ, 4096 ≤ X ∧ ∀ (C : CircleMethodData), C.e = e → X ≤ C.x0 →
      (∀ i : Fin C.s, ∀ hi : i.1 + 1 < C.s, C.x ⟨i.1 + 1, hi⟩ = 2 * C.x i) →
      (∀ b ∈ C.B, b ∣ (C.y0 ^ 2).factorial) →
      (∀ i : Fin C.s, C.t ≤ (C.Q i).card) →
      (∀ i : Fin C.s, ∀ hi : i.1 + 1 < C.s, 3 * (C.y ⟨i.1 + 1, hi⟩) ^ (C.t - 2) < C.R i) ∧
      (∀ i : Fin C.s, (C.R i : ℝ) * Real.exp (-((C.y i : ℝ) ^ 5)) ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ i.1) ∧
      ((C.m : ℝ) * Real.exp (-((C.y C.iLast : ℝ) ^ 5)) ≤ 1 / 8) := by
  let t : ℕ := 10 * e
  let U_ov : ℕ := 3 * 2 ^ (e * (t - 2)) + 1
  refine ⟨max 4096 (max (16 * e + 16) U_ov), le_max_left _ _, ?_⟩
  intro C hCe hx0_ge hx_dbl hB_dvd hQ_ge_t
  subst hCe
  have hx0_4096 : 4096 ≤ C.x0 := le_trans (le_max_left _ _) hx0_ge
  have hxi_4096 : ∀ i : Fin C.s, 4096 ≤ C.x i := fun i => le_trans hx0_4096 (C.x_mono (Nat.zero_le i.1))
  have hxi_16e : ∀ i : Fin C.s, 16 * C.e + 16 ≤ C.x i := fun i =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx0_ge)) (C.x_mono (Nat.zero_le i.1))
  have hxi_ov : ∀ i : Fin C.s, U_ov ≤ C.x i := fun i =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx0_ge)) (C.x_mono (Nat.zero_le i.1))
  have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9; linarith
  have he4 : Real.exp (-4 : ℝ) ≤ 1 / 16 := by
    have h4 : (-4 : ℝ) = ((4 : ℕ) : ℝ) * (-1 : ℝ) := by norm_num
    rw [h4, Real.exp_nat_mul]
    calc (Real.exp (-1 : ℝ)) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le he1 4
      _ = 1 / 16 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- `h_overlap`
    intro i hi
    have hu4096 := hxi_4096 i
    have hQi_sub : C.Q i ⊆ C.QLe i := fun q hq =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hq⟩
    have hQLe_sub : C.QLe i ⊆ C.QAll := fun q hq => by
      rw [CircleMethodData.QLe, Finset.mem_biUnion] at hq
      rcases hq with ⟨j, _, hqj⟩; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hqj⟩
    have hR_ge : (C.y i) ^ C.t ≤ C.R i := by
      have h1 : ∏ q ∈ C.Q i, q ≤ C.R i :=
        Finset.prod_le_prod_of_subset_of_one_le hQi_sub fun q hq _ =>
          (C.QAll_gt_one (by omega) (hQLe_sub hq)).le
      have h2 : (C.y i) ^ (C.Q i).card ≤ ∏ q ∈ C.Q i, q := by
        calc (C.y i) ^ (C.Q i).card = ∏ _q ∈ C.Q i, C.y i := (Finset.prod_const _).symm
          _ ≤ ∏ q ∈ C.Q i, q := Finset.prod_le_prod fun q hq => (C.hQ_mem i q hq).1
      have h3 : (C.y i) ^ C.t ≤ (C.y i) ^ (C.Q i).card :=
        Nat.pow_le_pow_right (by unfold CircleMethodData.y; exact pow_pos (by omega) _) (hQ_ge_t i)
      exact le_trans h3 (le_trans h2 h1)
    have hstep_eq : C.y ⟨i.1 + 1, hi⟩ = 2 ^ C.e * C.y i := by
      unfold CircleMethodData.y; rw [hx_dbl i hi, mul_pow]
    rw [hstep_eq, mul_pow, ← pow_mul]
    have h3lt : 3 * 2 ^ (C.e * (C.t - 2)) < (C.y i) ^ 2 := by
      have h1 : 3 * 2 ^ (C.e * (C.t - 2)) < C.x i := by
        have := hxi_ov i; dsimp only [U_ov, t] at this; unfold CircleMethodData.t; omega
      have h2 : C.x i ≤ (C.y i) ^ 2 := by
        unfold CircleMethodData.y; rw [← pow_mul]; exact Nat.le_self_pow (by omega) _
      omega
    have hexp : C.t = (C.t - 2) + 2 := by unfold CircleMethodData.t; omega
    calc 3 * (2 ^ (C.e * (C.t - 2)) * (C.y i) ^ (C.t - 2))
        = (3 * 2 ^ (C.e * (C.t - 2))) * (C.y i) ^ (C.t - 2) := by ring
      _ < (C.y i) ^ 2 * (C.y i) ^ (C.t - 2) :=
          Nat.mul_lt_mul_of_pos_right h3lt (pow_pos (by unfold CircleMethodData.y; exact pow_pos (by omega) _) _)
      _ = (C.y i) ^ C.t := by rw [← pow_add, add_comm, ← hexp]
      _ ≤ C.R i := hR_ge
  · -- `h_sum_mid`
    intro i
    have hu4096 := hxi_4096 i
    have hu16e := hxi_16e i
    have hR_le := C.R_le_pow hx_dbl i
    have hR_pos : (0 : ℝ) < (C.R i : ℝ) := by
      have hpos : 0 < C.R i := by
        unfold CircleMethodData.R
        refine Finset.prod_pos fun q hq => ?_
        rw [CircleMethodData.QLe, Finset.mem_biUnion] at hq
        rcases hq with ⟨j, _, hqj⟩
        have := hxi_4096 j
        exact lt_of_lt_of_le (pow_pos (by omega) _) (C.hQ_mem j q hqj).1
      exact_mod_cast hpos
    have hlogR : Real.log (C.R i : ℝ) ≤ 4 * (C.e : ℝ) * (C.x i : ℝ) ^ 2 := by
      have h1 : (C.R i : ℝ) ≤ (2 * (C.x i : ℝ)) ^ (2 * C.e * C.x i) := by exact_mod_cast hR_le
      have h2 := Real.log_le_log hR_pos h1
      rw [Real.log_pow] at h2
      have h3 : Real.log (2 * (C.x i : ℝ)) ≤ 2 * (C.x i : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (C.x i : ℝ))]
      calc Real.log (C.R i : ℝ)
          ≤ ((2 * C.e * C.x i : ℕ) : ℝ) * Real.log (2 * (C.x i : ℝ)) := h2
        _ ≤ ((2 * C.e * C.x i : ℕ) : ℝ) * (2 * (C.x i : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ = 4 * (C.e : ℝ) * (C.x i : ℝ) ^ 2 := by push_cast; ring
    have h4e_le : 4 * (C.e : ℝ) * (C.x i : ℝ) ^ 2 ≤ (C.y i : ℝ) ^ 5 / 2 := by
      have hu3 : (C.x i : ℝ) ^ 3 ≤ (C.y i : ℝ) ^ 5 := by
        unfold CircleMethodData.y; push_cast; rw [← pow_mul]
        exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ C.x i)) (by omega)
      have h8e : 8 * (C.e : ℝ) ≤ (C.x i : ℝ) := by exact_mod_cast (by omega : 8 * C.e ≤ C.x i)
      have hmul := mul_le_mul_of_nonneg_right h8e (by positivity : 0 ≤ (C.x i : ℝ) ^ 2)
      nlinarith
    have hi_le : (4 : ℝ) + (i.1 : ℝ) ≤ (C.y i : ℝ) ^ 5 / 2 := by
      have hxi_ge_2i : 2 ^ i.1 * 4096 ≤ C.x i :=
        le_trans (Nat.mul_le_mul_left _ hx0_4096) (C.x_ge_pow_two i)
      have h2i_ge : i.1 ≤ 2 ^ i.1 := (Nat.lt_two_pow_self (n := i.1)).le
      have hxi_ge_i : 4 + i.1 ≤ C.x i := by nlinarith
      have hxi_le_y5 : 2 * C.x i ≤ (C.y i) ^ 5 := by
        unfold CircleMethodData.y; rw [← pow_mul]
        have h2 : C.x i * C.x i ≤ (C.x i) ^ (C.e * 5) := by
          rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have hnat : 2 * (4 + i.1) ≤ (C.y i) ^ 5 := by omega
      have hreal : (2 : ℝ) * (4 + (i.1 : ℝ)) ≤ (C.y i : ℝ) ^ 5 := by exact_mod_cast hnat
      linarith
    have hR_exp : (C.R i : ℝ) * Real.exp (-((C.y i : ℝ) ^ 5)) ≤ Real.exp (-((4 : ℝ) + (i.1 : ℝ))) := by
      rw [← Real.exp_log hR_pos, ← Real.exp_add]
      apply Real.exp_le_exp.mpr; linarith
    have hexp_bound : Real.exp (-((4 : ℝ) + (i.1 : ℝ))) ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ i.1 := by
      rw [neg_add, Real.exp_add]
      have hei : Real.exp (-(i.1 : ℝ)) ≤ (1 / 2 : ℝ) ^ i.1 := by
        have hi_eq : -(i.1 : ℝ) = (i.1 : ℝ) * (-1 : ℝ) := by ring
        rw [hi_eq, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le he1 i.1
      exact mul_le_mul he4 hei (Real.exp_pos _).le (by norm_num)
    exact le_trans hR_exp hexp_bound
  · -- `h_sum_top`
    have hu4096 := hxi_4096 C.iLast
    have hm_pos_r : (0 : ℝ) < (C.m : ℝ) := Nat.cast_pos.mpr C.hm_pos
    have hlogm := C.log_m_le hx_dbl hB_dvd hx0_4096 (hxi_16e C.iLast)
    have h4e_le_5e : 2 * (C.x C.iLast : ℝ) ^ (4 * C.e) + 4 ≤ (C.y C.iLast : ℝ) ^ 5 := by
      have hrew : (C.y C.iLast : ℝ) ^ 5 = (C.x C.iLast : ℝ) ^ (4 * C.e) * (C.x C.iLast : ℝ) ^ C.e := by
        unfold CircleMethodData.y; push_cast; rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [hrew]
      have hxe_ge : (16 : ℝ) ≤ (C.x C.iLast : ℝ) ^ C.e := by
        exact_mod_cast le_trans (by omega) (Nat.le_self_pow (by omega) (C.x C.iLast))
      have hx4e_ge : (1 : ℝ) ≤ (C.x C.iLast : ℝ) ^ (4 * C.e) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ C.x C.iLast))
      nlinarith
    have hm_exp : (C.m : ℝ) * Real.exp (-((C.y C.iLast : ℝ) ^ 5)) ≤ Real.exp (-4 : ℝ) := by
      rw [← Real.exp_log hm_pos_r, ← Real.exp_add]
      apply Real.exp_le_exp.mpr; linarith
    linarith

private lemma threshold_main (e : ℕ) (he : 2 ≤ e) (ε_lo α_hi : ℝ)
    (hε_lo : 0 < ε_lo) (hα_hi : 1 + ε_lo ≤ α_hi) :
    ∃ X : ℕ, 4096 ≤ X ∧ ∀ (C : CircleMethodData), C.e = e → X ≤ C.x0 →
      (∀ i : Fin C.s, ∀ hi : i.1 + 1 < C.s, C.x ⟨i.1 + 1, hi⟩ = 2 * C.x i) →
      (∀ b ∈ C.B, b ∣ (C.y0 ^ 2).factorial) →
      1 + ε_lo ≤ C.α → C.α ≤ α_hi →
      4 * (C.m : ℝ) * (max 1 (C.α - 1)) ^ C.D.card ≤ C.α ^ C.D.card := by
  have hα_hi_pos : 0 < α_hi := by linarith
  let δ_min : ℝ := Real.log (1 + min ε_lo (1 / α_hi))
  have hδ_min_pos : 0 < δ_min := by
    apply Real.log_pos
    have : 0 < min ε_lo (1 / α_hi) := lt_min hε_lo (by positivity)
    linarith
  let km : ℕ := 8 * e + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let R2_reqM : ℕ := Nat.ceil ((3 * (4 : ℝ) ^ (4 * e) / δ_min + 1) * (km.factorial : ℝ) /
    (Real.log 2) ^ km) + 1
  refine ⟨max (max 240000 (16 * e + 16)) (R2_reqM ^ 2),
    le_trans (by omega) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro C hCe hx0_ge hx_dbl hB_dvd hα_lo hα_hi'
  subst hCe
  have hx0_240k : 240000 ≤ C.x0 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx0_ge)
  have hx0_16e : 16 * C.e + 16 ≤ C.x0 := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx0_ge)
  have hx0_r2 : R2_reqM ^ 2 ≤ C.x0 := le_trans (le_max_right _ _) hx0_ge
  have hu_240k : 240000 ≤ C.x C.iLast := le_trans hx0_240k (C.x_mono (Nat.zero_le _))
  have hu_16e : 16 * C.e + 16 ≤ C.x C.iLast := le_trans hx0_16e (C.x_mono (Nat.zero_le _))
  have hm_pos_r : (0 : ℝ) < (C.m : ℝ) := Nat.cast_pos.mpr C.hm_pos
  have hα_pos : 0 < C.α := by linarith
  have hmax_pos : 0 < max 1 (C.α - 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hratio_ge : 1 + min ε_lo (1 / α_hi) ≤ C.α / max 1 (C.α - 1) := by
    rcases le_total 1 (C.α - 1) with hge | hle
    · rw [max_eq_right hge]
      have hsub_pos : 0 < C.α - 1 := by linarith
      have hrew : C.α / (C.α - 1) = 1 + 1 / (C.α - 1) := by field_simp [hsub_pos.ne']; ring
      rw [hrew]
      have h1 : 1 / α_hi ≤ 1 / (C.α - 1) := one_div_le_one_div_of_le hsub_pos (by linarith)
      have h2 : min ε_lo (1 / α_hi) ≤ 1 / α_hi := min_le_right _ _
      linarith
    · rw [max_eq_left hle, div_one]
      have h2 : min ε_lo (1 / α_hi) ≤ ε_lo := min_le_left _ _
      linarith
  have hδ_le : δ_min ≤ Real.log (C.α / max 1 (C.α - 1)) :=
    Real.log_le_log (by have := lt_min hε_lo (by positivity : 0 < 1 / α_hi); linarith) hratio_ge
  set m_sq := Nat.sqrt (C.x C.iLast)
  have hmsq_ge_req : R2_reqM ≤ m_sq := by
    have h1 : R2_reqM ≤ C.r2 := Nat.le_sqrt.mpr (by simpa [sq] using hx0_r2)
    have h2 : C.r2 ≤ m_sq := Nat.sqrt_le_sqrt (C.x_mono (Nat.zero_le _))
    exact le_trans h1 h2
  have hmsq_le_Q : m_sq ≤ (C.Q C.iLast).card := by
    have hlog_pos : 0 < Real.log (C.x C.iLast : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.x C.iLast))
    have h1 : (m_sq : ℝ) ≤ (C.x C.iLast : ℝ) / (10 * Real.log (C.x C.iLast : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      apply le_of_pow_le_pow_real (k := 4) (by omega) (Nat.cast_nonneg _)
      have hlog4 := log_pow_le_factorial_mul (x := (C.x C.iLast : ℝ)) (by exact_mod_cast (by omega : 1 ≤ C.x C.iLast)) 4
      have hmsq2 : (m_sq : ℝ) ^ 2 ≤ (C.x C.iLast : ℝ) := by
        have : m_sq * m_sq ≤ C.x C.iLast := Nat.sqrt_le _
        have h' : (m_sq : ℝ) * (m_sq : ℝ) ≤ (C.x C.iLast : ℝ) := by exact_mod_cast this
        nlinarith
      have hmsq4 : (m_sq : ℝ) ^ 4 ≤ (C.x C.iLast : ℝ) ^ 2 := by
        calc (m_sq : ℝ) ^ 4 = ((m_sq : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ (C.x C.iLast : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hmsq2 2
      have hu240 : (240000 : ℝ) ≤ (C.x C.iLast : ℝ) := by exact_mod_cast hu_240k
      calc ((m_sq : ℝ) * (10 * Real.log (C.x C.iLast : ℝ))) ^ 4
          = 10000 * (m_sq : ℝ) ^ 4 * (Real.log (C.x C.iLast : ℝ)) ^ 4 := by ring
        _ ≤ 10000 * (C.x C.iLast : ℝ) ^ 2 * (((Nat.factorial 4 : ℕ) : ℝ) * (C.x C.iLast : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmsq4 (by norm_num)) hlog4 (by positivity) (by positivity)
        _ = 240000 * (C.x C.iLast : ℝ) ^ 3 := by norm_num; ring
        _ ≤ (C.x C.iLast : ℝ) * (C.x C.iLast : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hu240 (by positivity)
        _ = (C.x C.iLast : ℝ) ^ 4 := by ring
    exact_mod_cast le_trans h1 (C.hQ_card_lb C.iLast)
  have hlog4m : Real.log (4 * (C.m : ℝ)) ≤ 3 * (C.x C.iLast : ℝ) ^ (4 * C.e) := by
    have hlogm := C.log_m_le hx_dbl hB_dvd (by omega) hu_16e
    have hlog4 : Real.log 4 ≤ (C.x C.iLast : ℝ) ^ (4 * C.e) := by
      have h4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h4x : (4 : ℝ) ≤ (C.x C.iLast : ℝ) ^ (4 * C.e) := by
        exact_mod_cast le_trans (by omega) (Nat.le_self_pow (by omega) (C.x C.iLast))
      linarith
    rw [Real.log_mul (by norm_num) hm_pos_r.ne']; linarith
  have h2pow_ge : 3 * (C.x C.iLast : ℝ) ^ (4 * C.e) / δ_min + 1 ≤ (2 : ℝ) ^ m_sq := by
    have hu_le : C.x C.iLast ≤ 4 * m_sq ^ 2 := le_four_mul_sqrt_sq (by omega)
    have hu4e_le : (C.x C.iLast : ℝ) ^ (4 * C.e) ≤ (4 : ℝ) ^ (4 * C.e) * (m_sq : ℝ) ^ (8 * C.e) := by
      calc (C.x C.iLast : ℝ) ^ (4 * C.e)
          ≤ ((4 * m_sq ^ 2 : ℕ) : ℝ) ^ (4 * C.e) := by exact_mod_cast Nat.pow_le_pow_left hu_le (4 * C.e)
        _ = (4 : ℝ) ^ (4 * C.e) * (m_sq : ℝ) ^ (8 * C.e) := by
            push_cast; rw [mul_pow, ← pow_mul, show 2 * (4 * C.e) = 8 * C.e by ring]
    have hexp_eq : (2 : ℝ) ^ m_sq = Real.exp ((m_sq : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hexp_eq]
    have hexp_lb := pow_div_factorial_le_exp (by positivity : 0 ≤ (m_sq : ℝ) * Real.log 2) km
    have hceil : (3 * (4 : ℝ) ^ (4 * C.e) / δ_min + 1) * (km.factorial : ℝ) / (Real.log 2) ^ km ≤ (m_sq : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hmsq_ge_req)
    have hmsq_ge1 : (1 : ℝ) ≤ (m_sq : ℝ) ^ (8 * C.e) :=
      one_le_pow₀ (by have : 1 ≤ m_sq := le_trans (Nat.le_add_left 1 _) hmsq_ge_req; exact_mod_cast this)
    have hstep1 : 3 * (C.x C.iLast : ℝ) ^ (4 * C.e) / δ_min + 1 ≤
        (3 * (4 : ℝ) ^ (4 * C.e) / δ_min + 1) * (m_sq : ℝ) ^ (8 * C.e) := by
      have h1 : 3 * (C.x C.iLast : ℝ) ^ (4 * C.e) / δ_min ≤
          (3 * (4 : ℝ) ^ (4 * C.e) / δ_min) * (m_sq : ℝ) ^ (8 * C.e) := by
        have hmul := mul_le_mul_of_nonneg_left hu4e_le (by positivity : 0 ≤ 3 / δ_min)
        have hrew1 : 3 * (C.x C.iLast : ℝ) ^ (4 * C.e) / δ_min =
            3 / δ_min * (C.x C.iLast : ℝ) ^ (4 * C.e) := by ring
        have hrew2 : 3 * (4 : ℝ) ^ (4 * C.e) / δ_min * (m_sq : ℝ) ^ (8 * C.e) =
            3 / δ_min * ((4 : ℝ) ^ (4 * C.e) * (m_sq : ℝ) ^ (8 * C.e)) := by ring
        linarith
      linarith
    have hstep2 : (3 * (4 : ℝ) ^ (4 * C.e) / δ_min + 1) * (m_sq : ℝ) ^ (8 * C.e) ≤
        ((m_sq : ℝ) * Real.log 2) ^ km / (km.factorial : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos km)), mul_pow]
      have hk_eq : km = 8 * C.e + 1 := rfl
      rw [hk_eq, pow_succ (m_sq : ℝ) (8 * C.e)]
      have hmul := (div_le_iff₀ (by positivity : 0 < (Real.log 2) ^ km)).mp hceil
      rw [hk_eq] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (m_sq : ℝ) ^ (8 * C.e))
      linarith
    exact le_trans hstep1 (le_trans hstep2 hexp_lb)
  have hD_ge : 3 * (C.x C.iLast : ℝ) ^ (4 * C.e) / δ_min ≤ (C.D.card : ℝ) := by
    have h1 : 2 ^ m_sq - 1 ≤ C.D.card :=
      le_trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hmsq_le_Q) 1)
        (C.two_pow_card_Q_sub_one_le_card_D (by omega))
    have h2 : 2 ^ m_sq ≤ C.D.card + 1 := by
      have : 1 ≤ 2 ^ m_sq := Nat.one_le_pow _ _ two_pos; omega
    have h2r : (2 : ℝ) ^ m_sq ≤ (C.D.card : ℝ) + 1 := by exact_mod_cast h2
    linarith
  have hlog_ineq : Real.log (4 * (C.m : ℝ)) ≤ (C.D.card : ℝ) * Real.log (C.α / max 1 (C.α - 1)) := by
    have h1 : 3 * (C.x C.iLast : ℝ) ^ (4 * C.e) ≤ (C.D.card : ℝ) * δ_min :=
      (div_le_iff₀ hδ_min_pos).mp hD_ge
    have h2 : (C.D.card : ℝ) * δ_min ≤ (C.D.card : ℝ) * Real.log (C.α / max 1 (C.α - 1)) :=
      mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg _)
    linarith
  have hexp_ineq := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_log (by positivity), Real.exp_nat_mul,
      Real.exp_log (div_pos hα_pos hmax_pos), div_pow, le_div_iff₀ (pow_pos hmax_pos _)] at hexp_ineq
  exact hexp_ineq

/-! ### Main Asymptotic Threshold Wrapper `exists_x0_circleMethod` -/

/-- For any fixed `e ≥ 2`, `ε_lo > 0`, `α_hi ≥ 1 + ε_lo`, there exists a threshold `X0`
(independent of `s`, `B`, `E`, `Q`, `m`, `r_target`) such that every dyadic `CircleMethodData`
with `x0 ≥ X0`, `1 + ε_lo ≤ α ≤ α_hi`, `b ∣ (y0^2)!`, and Hypothesis 3 has at least two
solutions (`2 ≤ solCount D m r_target`). -/
theorem exists_x0_circleMethod (e : ℕ) (he : 2 ≤ e) (ε_lo α_hi : ℝ)
    (hε_lo : 0 < ε_lo) (hα_hi : 1 + ε_lo ≤ α_hi) :
    ∃ X0 : ℕ, 4096 ≤ X0 ∧
      ∀ (C : CircleMethodData),
        C.e = e →
        X0 ≤ C.x0 →
        (∀ i : Fin C.s, ∀ hi : i.1 + 1 < C.s, C.x ⟨i.1 + 1, hi⟩ = 2 * C.x i) →
        (∀ b ∈ C.B, b ∣ (C.y0 ^ 2).factorial) →
        1 + ε_lo ≤ C.α →
        C.α ≤ α_hi →
        (∀ h : ℤ, (C.y0 : ℤ) ≤ 2 * |h| → |h| ≤ (C.y0 : ℤ) ^ (C.t - 2) →
          (C.r2 : ℝ) ≤ ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2) →
        2 ≤ solCount C.D C.m C.r_target := by
  have hα_hi_pos : 0 < α_hi := by linarith
  let c_min : ℝ := 8 * ε_lo / α_hi ^ 2
  have hc_min_pos : 0 < c_min := by positivity
  obtain ⟨X2, hX2_4096, h2⟩ := threshold_range2 e he c_min hc_min_pos
  obtain ⟨X3, _, h3⟩ := threshold_range3 e he c_min hc_min_pos
  obtain ⟨Xd, _, hd⟩ := threshold_decay e he c_min hc_min_pos
  obtain ⟨Xo, _, ho⟩ := threshold_overlap_and_sums e he
  obtain ⟨Xm, _, hm⟩ := threshold_main e he ε_lo α_hi hε_lo hα_hi
  refine ⟨max X2 (max X3 (max Xd (max Xo Xm))), le_trans hX2_4096 (le_max_left _ _), ?_⟩
  intro C hCe hx0_ge hx_dbl hB_dvd hα_lo hα_hi' h_hyp3
  have hcAlpha_ge : c_min ≤ C.cAlpha := by
    unfold CircleMethodData.cAlpha c_min
    have hα_pos : 0 < C.α := by linarith
    have hα1 : 0 ≤ C.α - 1 := by linarith
    exact div_le_div₀ (by positivity) (by linarith) (by positivity)
      (pow_le_pow_left₀ hα_pos.le hα_hi' 2)
  have ⟨hr8, h_r2⟩ := h2 C hCe (le_trans (le_max_left _ _) hx0_ge) hcAlpha_ge
  have h_r3 := h3 C hCe (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx0_ge) hcAlpha_ge
  have ⟨h_card, h_da, h_dc, h_dt⟩ :=
    hd C hCe (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx0_ge) hcAlpha_ge
  have ⟨h_ov, h_sm, h_st⟩ :=
    ho C hCe (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hx0_ge)
      hx_dbl hB_dvd (fun i => le_trans (by omega) (h_card i))
  have h_mn :=
    hm C hCe (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hx0_ge)
      hx_dbl hB_dvd hα_lo hα_hi'
  exact C.larsen_theorem4_core hr8 h_r2 h_hyp3 h_r3 h_card h_da h_dc h_dt h_ov h_sm h_st h_mn

end JSP000264
