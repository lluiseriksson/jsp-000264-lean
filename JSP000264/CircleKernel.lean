import JSP000264.Defs

open Filter Set Finset Nat Real Complex
open scoped Real

namespace JSP000264

/-! ### Complex exponential kernel, centered residues, and finite Fourier orthogonality -/

/-- Additive character `e(x) = exp(2 π i x)`. -/
noncomputable def eC (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; push_cast; rw [mul_add, Complex.exp_add]

lemma prod_eC {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ S, eC (f i) = eC (∑ i ∈ S, f i) := by
  induction S using Finset.cons_induction with
  | empty => simp [eC_zero]
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, eC_add]

lemma eC_neg (x : ℝ) : eC (-x) = (eC x)⁻¹ := by
  unfold eC; push_cast; rw [mul_neg, Complex.exp_neg]

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have h : (2 : ℂ) * Real.pi * Complex.I * (((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eC_nat_mul (n : ℕ) (x : ℝ) : (eC x) ^ n = eC ((n : ℝ) * x) := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma eC_int_mul (k : ℤ) (x : ℝ) : (eC x) ^ k = eC ((k : ℝ) * x) := by
  unfold eC
  rw [← Complex.exp_int_mul]
  congr 1; push_cast; ring

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eC_eq_cos_add_sin (x : ℝ) :
    eC x = (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
  unfold eC
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma eC_eq_one_iff (x : ℝ) : eC x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  unfold eC
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = (x : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have hx : (x : ℂ) = (n : ℂ) := mul_right_cancel₀ h2pi hn
    exact_mod_cast hx
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- Symmetric integer interval of length `m` centered around `0`:
`[-((m-1)/2), m - ((m-1)/2))`, so every `h ∈ symIco m` satisfies `2 * |h| ≤ m` and `0 ∈ symIco m`. -/
def symIco (m : ℕ) : Finset ℤ :=
  Finset.Ico (-(((m - 1) / 2 : ℕ) : ℤ)) (-(((m - 1) / 2 : ℕ) : ℤ) + (m : ℤ))

lemma card_symIco (m : ℕ) : (symIco m).card = m := by
  unfold symIco
  rw [Int.card_Ico]
  omega

lemma zero_mem_symIco {m : ℕ} (hm : 0 < m) : (0 : ℤ) ∈ symIco m := by
  unfold symIco; rw [Finset.mem_Ico]; omega

lemma two_mul_abs_le_of_mem_symIco {m : ℕ} {h : ℤ} (hh : h ∈ symIco m) :
    2 * |h| ≤ (m : ℤ) := by
  unfold symIco at hh; rw [Finset.mem_Ico] at hh
  rcases le_total 0 h with h0 | h0
  · rw [abs_of_nonneg h0]; omega
  · rw [abs_of_nonpos h0]; omega

/-- Finite Fourier orthogonality on `symIco m`. -/
lemma fourier_orth_symIco {m : ℕ} (hm : 0 < m) (r : ℤ) :
    ∑ h ∈ symIco m, eC ((h : ℝ) * (r : ℝ) / (m : ℝ)) =
      if (m : ℤ) ∣ r then (m : ℂ) else 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let a : ℤ := -(((m - 1) / 2 : ℕ) : ℤ)
  have hbij : ∑ h ∈ symIco m, eC ((h : ℝ) * (r : ℝ) / (m : ℝ)) =
      eC ((a : ℝ) * (r : ℝ) / (m : ℝ)) *
        ∑ j ∈ Finset.range m, (eC ((r : ℝ) / (m : ℝ))) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun h _ => (h - a).toNat)
    · intro h hh; unfold symIco at hh; rw [Finset.mem_Ico] at hh; rw [Finset.mem_range]; omega
    · intro h1 hh1 h2 hh2 heq
      unfold symIco at hh1 hh2; rw [Finset.mem_Ico] at hh1 hh2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨a + (j : ℤ), ?_, by omega⟩
      unfold symIco; rw [Finset.mem_Ico]; omega
    · intro h hh
      unfold symIco at hh; rw [Finset.mem_Ico] at hh
      rw [eC_nat_mul, ← eC_add]
      congr 1
      have hha : (((h - a).toNat : ℕ) : ℝ) = (h : ℝ) - (a : ℝ) := by
        have hnn : 0 ≤ h - a := by omega
        have : (((h - a).toNat : ℕ) : ℤ) = h - a := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      rw [hha]; ring
  rw [hbij]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have h1 : eC (((m : ℤ) * q : ℤ) / (m : ℝ)) = 1 := by
      have : ((m : ℤ) * q : ℝ) / (m : ℝ) = (q : ℝ) := by push_cast; field_simp [hm_ne]
      push_cast at this ⊢; rw [this]; exact eC_int q
    have h2 : eC ((a : ℝ) * ((m : ℤ) * q : ℤ) / (m : ℝ)) = 1 := by
      have : (a : ℝ) * (((m : ℤ) * q : ℤ) : ℝ) / (m : ℝ) = ((a * q : ℤ) : ℝ) := by
        push_cast; field_simp [hm_ne]
      rw [this]; exact eC_int (a * q)
    push_cast at h1 h2 ⊢
    rw [h2, h1]; simp
  · have hne1 : eC ((r : ℝ) / (m : ℝ)) ≠ 1 := by
      intro heq
      rw [eC_eq_one_iff] at heq
      rcases heq with ⟨q, hq⟩
      have hrm : (r : ℝ) = (q : ℝ) * (m : ℝ) := (div_eq_iff hm_ne).mp hq
      have hrm_int : r = (m : ℤ) * q := by
        have : (r : ℝ) = (((m : ℤ) * q : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact hdvd ⟨q, hrm_int⟩
    rw [geom_sum_eq hne1, eC_nat_mul]
    have hmr : (m : ℝ) * ((r : ℝ) / (m : ℝ)) = (r : ℝ) := by field_simp [hm_ne]
    rw [hmr, eC_int r, sub_self, zero_div, mul_zero]

/-! ### Centered residue modulo `d` -/

/-- Centered residue of `h : ℤ` modulo `d : ℕ` (for `0 < d`), lying in `(-d/2, d/2]`. -/
def centRem (h : ℤ) (d : ℕ) : ℤ :=
  if 2 * (h % (d : ℤ)) ≤ (d : ℤ) then h % (d : ℤ) else h % (d : ℤ) - (d : ℤ)

lemma centRem_dvd_sub {h : ℤ} {d : ℕ} (_hd : 0 < d) :
    (d : ℤ) ∣ (h - centRem h d) := by
  unfold centRem
  split_ifs
  · exact ⟨h / (d : ℤ), by linarith [Int.mul_ediv_add_emod h (d : ℤ)]⟩
  · exact ⟨h / (d : ℤ) + 1, by linarith [Int.mul_ediv_add_emod h (d : ℤ)]⟩

lemma two_mul_abs_centRem_le {h : ℤ} {d : ℕ} (hd : 0 < d) :
    2 * |centRem h d| ≤ (d : ℤ) := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hmod_nn : 0 ≤ h % (d : ℤ) := Int.emod_nonneg h hd_pos.ne'
  have hmod_lt : h % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos h hd_pos
  unfold centRem
  split_ifs with hle
  · rw [abs_of_nonneg hmod_nn]; exact hle
  · rw [abs_of_neg (by omega)]; omega

lemma centRem_eq_zero_iff {h : ℤ} {d : ℕ} (hd : 0 < d) :
    centRem h d = 0 ↔ (d : ℤ) ∣ h := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hmod_nn : 0 ≤ h % (d : ℤ) := Int.emod_nonneg h hd_pos.ne'
  have hmod_lt : h % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos h hd_pos
  rw [Int.dvd_iff_emod_eq_zero]
  unfold centRem
  split_ifs with hle
  · rfl
  · constructor <;> intro h <;> omega

lemma abs_centRem_le_of_dvd {h M : ℤ} {d : ℕ} (hd : 0 < d) (hM : (d : ℤ) ∣ M) :
    |centRem h d| ≤ |h - M| := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hmod : (h - M) % (d : ℤ) = h % (d : ℤ) := by
    rcases hM with ⟨q, rfl⟩
    rw [Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
  have hcent : centRem (h - M) d = centRem h d := by unfold centRem; rw [hmod]
  rw [← hcent]
  set r := h - M
  have h1 : 2 * |centRem r d| ≤ (d : ℤ) := two_mul_abs_centRem_le hd
  have h2 : (d : ℤ) ∣ (r - centRem r d) := centRem_dvd_sub hd
  rcases h2 with ⟨k, hk⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at hk
    have hr : r = centRem r d := sub_eq_zero.mp hk
    exact le_of_eq (congr_arg abs hr.symm)
  · have hkd : (d : ℤ) ≤ |(d : ℤ) * k| := by
      rw [abs_mul, abs_of_pos hd_pos]
      have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
      nlinarith
    have htri : |(d : ℤ) * k| ≤ |r| + |centRem r d| := by
      rw [← hk]; exact abs_sub r (centRem r d)
    omega

lemma centRem_eq_self_of_abs_le {h : ℤ} {d : ℕ} (hd : 0 < d) (h2 : 2 * |h| < (d : ℤ)) :
    centRem h d = h := by
  have h1 : (d : ℤ) ∣ (h - centRem h d) := centRem_dvd_sub hd
  have h3 : 2 * |centRem h d| ≤ (d : ℤ) := two_mul_abs_centRem_le hd
  rcases h1 with ⟨k, hk⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at hk; exact (sub_eq_zero.mp hk).symm
  · exfalso
    have hkd : (d : ℤ) ≤ |(d : ℤ) * k| := by
      rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hd)]
      have : 1 ≤ |k| := Int.one_le_abs hk0
      nlinarith
    have htri : |(d : ℤ) * k| ≤ |h| + |centRem h d| := by
      rw [← hk]; exact abs_sub h (centRem h d)
    omega

/-! ### Weighted character product `gAlpha` and `fTerm` -/

/-- Single factor `g_α(θ) = ((α - 1) e(-θ/α) + e((α - 1)θ/α)) / α`. -/
noncomputable def gAlpha (α θ : ℝ) : ℂ :=
  (((α - 1 : ℝ) : ℂ) * eC (-θ / α) + eC ((α - 1) * θ / α)) / (α : ℂ)

/-- Product `f(h) = ∏_{d ∈ D} g_α(h / d)`. -/
noncomputable def fTerm (D : Finset ℕ) (α : ℝ) (h : ℤ) : ℂ :=
  ∏ d ∈ D, gAlpha α ((h : ℝ) / (d : ℝ))

lemma gAlpha_zero {α : ℝ} (hα : α ≠ 0) : gAlpha α 0 = 1 := by
  unfold gAlpha
  simp only [neg_zero, zero_div, mul_zero, eC_zero, mul_one]
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  push_cast
  field_simp [hαC]
  ring

lemma fTerm_zero (D : Finset ℕ) {α : ℝ} (hα : α ≠ 0) : fTerm D α 0 = 1 := by
  unfold fTerm
  refine Finset.prod_eq_one fun d _ => ?_
  simp only [Int.cast_zero, zero_div]
  exact gAlpha_zero hα

/-- Weighted solution count `F_α(D)` for `m ∣ ∑_{d ∈ D'} (m/d) - r_target`. -/
noncomputable def weightedSolCount (D : Finset ℕ) (m : ℕ) (r_target : ℤ) (α : ℝ) : ℝ :=
  ∑ D' ∈ D.powerset.filter (fun D' => (m : ℤ) ∣ ((∑ d ∈ D', ((m / d : ℕ) : ℤ)) - r_target)),
    (α - 1) ^ (D.card - D'.card)

/-- Exact solution count `F(D)` for `m ∣ ∑_{d ∈ D'} (m/d) - r_target`. -/
def solCount (D : Finset ℕ) (m : ℕ) (r_target : ℤ) : ℕ :=
  (D.powerset.filter (fun D' => (m : ℤ) ∣ ((∑ d ∈ D', ((m / d : ℕ) : ℤ)) - r_target))).card

lemma weightedSolCount_le_solCount (D : Finset ℕ) (m : ℕ) (r_target : ℤ) {α : ℝ} (hα : 1 < α) :
    weightedSolCount D m r_target α ≤ (max 1 (α - 1)) ^ D.card * (solCount D m r_target : ℝ) := by
  unfold weightedSolCount solCount
  calc ∑ D' ∈ D.powerset.filter _, (α - 1) ^ (D.card - D'.card)
      ≤ ∑ _D' ∈ D.powerset.filter _, (max 1 (α - 1)) ^ D.card := by
        refine Finset.sum_le_sum fun D' hD' => ?_
        have h1 : (α - 1) ^ (D.card - D'.card) ≤ (max 1 (α - 1)) ^ (D.card - D'.card) :=
          pow_le_pow_left₀ (by linarith) (le_max_right _ _) _
        have h2 : (max 1 (α - 1)) ^ (D.card - D'.card) ≤ (max 1 (α - 1)) ^ D.card :=
          pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _)
        exact le_trans h1 h2
    _ = (max 1 (α - 1)) ^ D.card * ((D.powerset.filter _).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Key Fourier identity: when `w D = α * (r_target / m)`,
`F_α(D) = (α^|D| / m) * (1 + ∑_{h ∈ symIco m \ {0}} (fTerm D α h).re)`. -/
theorem weightedSolCount_eq_re_sum (D : Finset ℕ) (m : ℕ) (r_target : ℤ) (α : ℝ)
    (hm : 0 < m) (hα : 1 < α)
    (hD_pos : ∀ d ∈ D, 0 < d) (hD_dvd : ∀ d ∈ D, d ∣ m)
    (hw_eq : w D = α * ((r_target : ℝ) / (m : ℝ))) :
    weightedSolCount D m r_target α =
      (α ^ D.card / (m : ℝ)) *
        (1 + ∑ h ∈ (symIco m).erase 0, (fTerm D α h).re) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hα_ne : α ≠ 0 := by linarith
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_ne
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  -- Express `(weightedSolCount : ℂ)` via `fourier_orth_symIco`
  have hC : (weightedSolCount D m r_target α : ℂ) =
      ((α : ℂ) ^ D.card / (m : ℂ)) * ∑ h ∈ symIco m, fTerm D α h := by
    have hcastW : (weightedSolCount D m r_target α : ℂ) =
        ∑ D' ∈ D.powerset.filter (fun D' => (m : ℤ) ∣ ((∑ d ∈ D', ((m / d : ℕ) : ℤ)) - r_target)),
          ((α : ℂ) - 1) ^ (D.card - D'.card) := by
      unfold weightedSolCount
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun D' _ => by push_cast; rfl
    rw [hcastW]
    -- Rewrite indicator using `fourier_orth_symIco`
    have hstep1 : ∑ D' ∈ D.powerset.filter (fun D' => (m : ℤ) ∣ ((∑ d ∈ D', ((m / d : ℕ) : ℤ)) - r_target)),
          ((α : ℂ) - 1) ^ (D.card - D'.card) =
        (1 / (m : ℂ)) * ∑ D' ∈ D.powerset,
          (((α : ℂ) - 1) ^ (D.card - D'.card) *
            ∑ h ∈ symIco m, eC ((h : ℝ) * (((∑ d ∈ D', ((m / d : ℕ) : ℤ)) - r_target : ℤ) : ℝ) / (m : ℝ))) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun D' _ => ?_
      rw [fourier_orth_symIco hm]
      split_ifs
      · field_simp [hmC]
      · simp
    rw [hstep1]
    -- Swap sums over `D'` and `h`
    have hstep2 : ∑ D' ∈ D.powerset,
          (((α : ℂ) - 1) ^ (D.card - D'.card) *
            ∑ h ∈ symIco m, eC ((h : ℝ) * (((∑ d ∈ D', ((m / d : ℕ) : ℤ)) - r_target : ℤ) : ℝ) / (m : ℝ))) =
        ∑ h ∈ symIco m,
          eC (-(h : ℝ) * (r_target : ℝ) / (m : ℝ)) *
            ∑ D' ∈ D.powerset,
              ((α : ℂ) - 1) ^ (D.card - D'.card) * ∏ d ∈ D', eC ((h : ℝ) / (d : ℝ)) := by
      conv_lhs =>
        arg 2; ext D'
        rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D' hD' => ?_
      have hD'sub : D' ⊆ D := Finset.mem_powerset.mp hD'
      have hexp : eC ((h : ℝ) * (((∑ d ∈ D', ((m / d : ℕ) : ℤ)) - r_target : ℤ) : ℝ) / (m : ℝ)) =
          eC (-(h : ℝ) * (r_target : ℝ) / (m : ℝ)) * ∏ d ∈ D', eC ((h : ℝ) / (d : ℝ)) := by
        rw [prod_eC, ← eC_add]
        congr 1
        have hsum_cast : (∑ d ∈ D', ((m / d : ℕ) : ℝ)) / (m : ℝ) = ∑ d ∈ D', (1 : ℝ) / (d : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hD_pos d (hD'sub hd))
          rw [Nat.cast_div (hD_dvd d (hD'sub hd)) hd_pos.ne']
          field_simp [hm_ne, hd_pos.ne']
        rw [Int.cast_sub, Int.cast_sum]
        simp only [Int.cast_natCast]
        have hsum2 : (h : ℝ) * (∑ d ∈ D', ((m / d : ℕ) : ℝ)) / (m : ℝ) = ∑ d ∈ D', (h : ℝ) / (d : ℝ) := by
          rw [mul_div_assoc, hsum_cast, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
        rw [mul_sub, sub_div, hsum2]; ring
      rw [hexp]; ring
    rw [hstep2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    -- Use `Finset.prod_add` on `∏ d ∈ D, (eC (h / d) + (α - 1))`
    have hfac : ∑ D' ∈ D.powerset, ((α : ℂ) - 1) ^ (D.card - D'.card) * ∏ d ∈ D', eC ((h : ℝ) / (d : ℝ)) =
        ∏ d ∈ D, (((α : ℂ) - 1) + eC ((h : ℝ) / (d : ℝ))) := by
      have hcomm : ∏ d ∈ D, (((α : ℂ) - 1) + eC ((h : ℝ) / (d : ℝ))) =
          ∏ d ∈ D, (eC ((h : ℝ) / (d : ℝ)) + ((α : ℂ) - 1)) :=
        Finset.prod_congr rfl fun _ _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun D' hD' => ?_
      have hsub : D' ⊆ D := Finset.mem_powerset.mp hD'
      rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, mul_comm]
    rw [hfac]
    -- Absorb `eC (-h * r_target / m) = ∏_{d ∈ D} eC (-h / (d * α))` into the product!
    have hphase : eC (-(h : ℝ) * (r_target : ℝ) / (m : ℝ)) =
        ∏ d ∈ D, eC (-((h : ℝ) / (d : ℝ)) / α) := by
      rw [prod_eC]
      congr 1
      have hsum : ∑ d ∈ D, -((h : ℝ) / (d : ℝ)) / α = -((h : ℝ) / α) * w D := by
        unfold w; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [hsum, hw_eq]
      field_simp [hα_ne, hm_ne]
    rw [hphase, ← Finset.prod_mul_distrib]
    have hprod_eq : ∏ d ∈ D, (eC (-((h : ℝ) / (d : ℝ)) / α) * (((α : ℂ) - 1) + eC ((h : ℝ) / (d : ℝ)))) =
        (α : ℂ) ^ D.card * fTerm D α h := by
      unfold fTerm gAlpha
      rw [Finset.prod_div_distrib, Finset.prod_const]
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hαC)]
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [mul_add, ← eC_add]
      have harg : -((h : ℝ) / (d : ℝ)) / α + (h : ℝ) / (d : ℝ) = (α - 1) * ((h : ℝ) / (d : ℝ)) / α := by
        field_simp [hα_ne]; ring
      rw [harg]
      push_cast; ring
    rw [hprod_eq]
    ring
  have hre := congr_arg Complex.re hC
  simp only [Complex.ofReal_re] at hre
  have hcoeff : ((α : ℂ) ^ D.card / (m : ℂ)) = (((α ^ D.card / (m : ℝ) : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [hcoeff, Complex.re_ofReal_mul] at hre
  rw [hre]
  congr 1
  rw [← Finset.add_sum_erase _ _ (zero_mem_symIco hm), fTerm_zero D hα_ne,
      Complex.add_re, Complex.one_re, Complex.re_sum]

/-! ### Exact modulus decay and Jordan's inequality -/

/-- Jordan's inequality: for `|x| ≤ 1 / 2`, `2 * |x| ≤ |Real.sin (π * x)|`. -/
lemma two_mul_abs_le_abs_sin_pi {x : ℝ} (hx : |x| ≤ 1 / 2) :
    2 * |x| ≤ |Real.sin (Real.pi * x)| := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → 2 * t ≤ Real.sin (Real.pi * t) := by
    intro t ht0 ht1
    -- Split at `t0 = Real.arccos (2 / Real.pi) / Real.pi ∈ [0, 1/2]`
    have hpi_gt2 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have h2pi_nn : (0 : ℝ) ≤ 2 / Real.pi := by positivity
    have h2pi_mem : 2 / Real.pi ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith, (div_le_one Real.pi_pos).mpr hpi_gt2.le⟩
    let t0 : ℝ := Real.arccos (2 / Real.pi) / Real.pi
    have ht0_nn : 0 ≤ t0 := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    have ht0_le : t0 ≤ 1 / 2 := by
      dsimp only [t0]
      rw [div_le_iff₀ Real.pi_pos]
      have h1 : Real.arccos (2 / Real.pi) ≤ Real.pi / 2 := by
        rw [← Real.arccos_zero]
        exact Real.arccos_le_arccos (by positivity)
      linarith
    have hderiv : ∀ u : ℝ, HasDerivAt (fun y => Real.sin (Real.pi * y) - 2 * y)
        (Real.cos (Real.pi * u) * Real.pi - 2) u := fun u => by
      have h1 : HasDerivAt (fun y => Real.pi * y) Real.pi u := by
        simpa using (hasDerivAt_id u).const_mul Real.pi
      have h2 := (Real.hasDerivAt_sin (Real.pi * u)).comp u h1
      have h3 : HasDerivAt (fun y => 2 * y) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      exact h2.sub h3
    rcases le_total t t0 with hlt | hge
    · -- On `[0, t0]`, derivative is `≥ 0`, so `f(t) ≥ f(0) = 0`
      have hmono : MonotoneOn (fun y => Real.sin (Real.pi * y) - 2 * y) (Set.Icc 0 t0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
        · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).sub
            (continuous_const.mul continuous_id)).continuousOn
        · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hderiv u).deriv]
          have hu_le : Real.pi * u ≤ Real.arccos (2 / Real.pi) := by
            have := (le_div_iff₀ Real.pi_pos).mp hu.2.le
            linarith
          have hcos : 2 / Real.pi ≤ Real.cos (Real.pi * u) := by
            rw [← Real.cos_arccos h2pi_mem.1 h2pi_mem.2]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1.le)
              (Real.arccos_le_pi _) hu_le
          have := (div_le_iff₀ Real.pi_pos).mp hcos
          linarith
      have h0 := hmono ⟨le_rfl, ht0_nn⟩ ⟨ht0, hlt⟩ ht0
      simp at h0; linarith
    · -- On `[t0, 1/2]`, derivative is `≤ 0`, so `f(t) ≥ f(1/2) = 0`
      have hanti : AntitoneOn (fun y => Real.sin (Real.pi * y) - 2 * y) (Set.Icc t0 (1 / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t0 (1 / 2))
        · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).sub
            (continuous_const.mul continuous_id)).continuousOn
        · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hderiv u).deriv]
          have hu_ge : Real.arccos (2 / Real.pi) ≤ Real.pi * u := by
            have := (div_le_iff₀ Real.pi_pos).mp hu.1.le
            linarith
          have hcos : Real.cos (Real.pi * u) ≤ 2 / Real.pi := by
            rw [← Real.cos_arccos h2pi_mem.1 h2pi_mem.2]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
              (by nlinarith [hu.2.le, Real.pi_pos]) hu_ge
          have := (le_div_iff₀ Real.pi_pos).mp hcos
          linarith
      have h1 := hanti ⟨hge, ht1⟩ ⟨ht0_le, le_rfl⟩ ht1
      dsimp only at h1
      have hsin_half : Real.sin (Real.pi * (1 / 2)) = 1 := by
        rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      rw [hsin_half] at h1
      linarith
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx ⊢
    have h := hnonneg x h0 hx
    exact le_trans h (le_abs_self _)
  · have hn0 : 0 ≤ -x := by linarith
    rw [abs_of_nonpos h0] at hx ⊢
    have h := hnonneg (-x) hn0 hx
    rw [show Real.pi * -x = -(Real.pi * x) by ring, Real.sin_neg] at h
    calc 2 * -x ≤ -Real.sin (Real.pi * x) := h
      _ ≤ |Real.sin (Real.pi * x)| := neg_le_abs _

/-- Exact modulus squared identity for `gAlpha α θ`. -/
lemma norm_gAlpha_sq {α : ℝ} (hα : 1 < α) (θ : ℝ) :
    ‖gAlpha α θ‖ ^ 2 = 1 - (4 * (α - 1) / α ^ 2) * (Real.sin (Real.pi * θ)) ^ 2 := by
  have hα_pos : 0 < α := by linarith
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  unfold gAlpha
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, div_pow]
  -- Compute `‖(α-1) eC(-θ/α) + eC((α-1)θ/α)‖^2 = ‖(α-1) + eC(θ)‖^2`!
  have hfactor : (((α - 1 : ℝ) : ℂ) * eC (-θ / α) + eC ((α - 1) * θ / α)) =
      eC (-θ / α) * (((α - 1 : ℝ) : ℂ) + eC θ) := by
    rw [mul_add, ← eC_add]
    have harg : -θ / α + θ = (α - 1) * θ / α := by field_simp [hα_pos.ne']; ring
    rw [harg]; ring
  rw [hfactor, norm_mul, norm_eC, one_mul]
  rw [eC_eq_cos_add_sin, ← Complex.normSq_eq_norm_sq]
  have hre : (((α - 1 : ℝ) : ℂ) + ((Real.cos (2 * Real.pi * θ) : ℂ) +
      (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I)).re = (α - 1) + Real.cos (2 * Real.pi * θ) := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
  have him : (((α - 1 : ℝ) : ℂ) + ((Real.cos (2 * Real.pi * θ) : ℂ) +
      (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I)).im = Real.sin (2 * Real.pi * θ) := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]
  rw [Complex.normSq_apply, hre, him]
  have hcs : Real.cos (2 * Real.pi * θ) ^ 2 + Real.sin (2 * Real.pi * θ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcos2 : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
    rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
  field_simp [hα_pos.ne']
  have hring : ((α - 1 + Real.cos (2 * Real.pi * θ)) ^ 2 + Real.sin (2 * Real.pi * θ) ^ 2) =
      α ^ 2 - 4 * (α - 1) * Real.sin (Real.pi * θ) ^ 2 := by
    calc (α - 1 + Real.cos (2 * Real.pi * θ)) ^ 2 + Real.sin (2 * Real.pi * θ) ^ 2
        = (α - 1) ^ 2 + 2 * (α - 1) * Real.cos (2 * Real.pi * θ) +
            (Real.cos (2 * Real.pi * θ) ^ 2 + Real.sin (2 * Real.pi * θ) ^ 2) := by ring
      _ = (α - 1) ^ 2 + 2 * (α - 1) * (1 - 2 * Real.sin (Real.pi * θ) ^ 2) + 1 := by
            rw [hcs, hcos2]
      _ = α ^ 2 - 4 * (α - 1) * Real.sin (Real.pi * θ) ^ 2 := by ring
  linarith

/-- Unconditional exponential decay bound on `‖gAlpha α (h / d)‖`. -/
lemma norm_gAlpha_le_exp {α : ℝ} (hα : 1 < α) (h : ℤ) {d : ℕ} (hd : 0 < d) :
    ‖gAlpha α ((h : ℝ) / (d : ℝ))‖ ≤
      Real.exp (-(8 * (α - 1) / α ^ 2) * ((centRem h d : ℝ) / (d : ℝ)) ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα_pos : 0 < α := by linarith
  -- `sin (π * h / d)^2 = sin (π * centRem h d / d)^2`
  have hsin_eq : Real.sin (Real.pi * ((h : ℝ) / (d : ℝ))) ^ 2 =
      Real.sin (Real.pi * ((centRem h d : ℝ) / (d : ℝ))) ^ 2 := by
    rcases centRem_dvd_sub hd (h := h) with ⟨k, hk⟩
    have hdiff : (h : ℝ) / (d : ℝ) = (centRem h d : ℝ) / (d : ℝ) + (k : ℝ) := by
      have hk' : (h : ℝ) - (centRem h d : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hk
      field_simp [hd_pos.ne']; linarith
    rw [hdiff, mul_add]
    have hshift : Real.sin (Real.pi * ((centRem h d : ℝ) / (d : ℝ)) + Real.pi * (k : ℝ)) =
        (-1 : ℝ) ^ k * Real.sin (Real.pi * ((centRem h d : ℝ) / (d : ℝ))) := by
      rw [mul_comm Real.pi (k : ℝ), Real.sin_add_int_mul_pi]
    rw [hshift, mul_pow]
    have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      norm_num
    rw [h1, one_mul]
  -- Jordan's inequality on `centRem h d / d`
  have habs_le : |(centRem h d : ℝ) / (d : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have h2 := two_mul_abs_centRem_le (h := h) hd
    have h2' : (2 : ℝ) * |(centRem h d : ℝ)| ≤ (d : ℝ) := by exact_mod_cast h2
    linarith
  have hjordan := two_mul_abs_le_abs_sin_pi habs_le
  have hsin_sq : 4 * ((centRem h d : ℝ) / (d : ℝ)) ^ 2 ≤
      Real.sin (Real.pi * ((h : ℝ) / (d : ℝ))) ^ 2 := by
    rw [hsin_eq]
    have hsq : (2 * |(centRem h d : ℝ) / (d : ℝ)|) ^ 2 ≤ |Real.sin (Real.pi * ((centRem h d : ℝ) / (d : ℝ)))| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hjordan 2
    rw [sq_abs] at hsq
    have h4 : (2 * |(centRem h d : ℝ) / (d : ℝ)|) ^ 2 = 4 * ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    linarith
  -- `‖g‖^2 ≤ 1 - 16(α-1)/α^2 * (h_d/d)^2 ≤ exp(-16(α-1)/α^2 * (h_d/d)^2) = (exp(-8...))^2`
  have hsq_le : ‖gAlpha α ((h : ℝ) / (d : ℝ))‖ ^ 2 ≤
      (Real.exp (-(8 * (α - 1) / α ^ 2) * ((centRem h d : ℝ) / (d : ℝ)) ^ 2)) ^ 2 := by
    rw [norm_gAlpha_sq hα, ← Real.exp_nat_mul]
    have h1 : 1 - (4 * (α - 1) / α ^ 2) * Real.sin (Real.pi * ((h : ℝ) / (d : ℝ))) ^ 2 ≤
        1 - (16 * (α - 1) / α ^ 2) * ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
      have hc : 0 ≤ 4 * (α - 1) / α ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsin_sq hc
      have h16 : (4 * (α - 1) / α ^ 2) * (4 * ((centRem h d : ℝ) / (d : ℝ)) ^ 2) =
          (16 * (α - 1) / α ^ 2) * ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by ring
      linarith
    have h2 : 1 - (16 * (α - 1) / α ^ 2) * ((centRem h d : ℝ) / (d : ℝ)) ^ 2 ≤
        Real.exp (-(16 * (α - 1) / α ^ 2) * ((centRem h d : ℝ) / (d : ℝ)) ^ 2) := by
      linarith [Real.add_one_le_exp (-(16 * (α - 1) / α ^ 2) * ((centRem h d : ℝ) / (d : ℝ)) ^ 2)]
    have h3 : (2 : ℕ) * (-(8 * (α - 1) / α ^ 2) * ((centRem h d : ℝ) / (d : ℝ)) ^ 2) =
        -(16 * (α - 1) / α ^ 2) * ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by push_cast; ring
    rw [h3]
    exact le_trans h1 h2
  nlinarith [norm_nonneg (gAlpha α ((h : ℝ) / (d : ℝ))),
    Real.exp_pos (-(8 * (α - 1) / α ^ 2) * ((centRem h d : ℝ) / (d : ℝ)) ^ 2)]

/-- Unconditional product decay bound on `‖fTerm D α h‖`. -/
theorem norm_fTerm_le_exp (D : Finset ℕ) {α : ℝ} (hα : 1 < α) (h : ℤ)
    (hD_pos : ∀ d ∈ D, 0 < d) :
    ‖fTerm D α h‖ ≤
      Real.exp (-(8 * (α - 1) / α ^ 2) * ∑ d ∈ D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2) := by
  unfold fTerm
  rw [norm_prod, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun d _ => norm_nonneg _)
    (fun d hd => norm_gAlpha_le_exp hα h (hD_pos d hd))

/-- Single-factor upper bound `‖gAlpha α θ‖ ≤ 1` for `1 < α`. -/
lemma norm_gAlpha_le_one {α : ℝ} (hα : 1 < α) (θ : ℝ) : ‖gAlpha α θ‖ ≤ 1 := by
  have hsq : ‖gAlpha α θ‖ ^ 2 ≤ 1 := by
    rw [norm_gAlpha_sq hα]
    have : 0 ≤ (4 * (α - 1) / α ^ 2) * (Real.sin (Real.pi * θ)) ^ 2 := by positivity
    linarith
  nlinarith [norm_nonneg (gAlpha α θ)]

/-! ### Phase control and positivity of `(fTerm D α h).re` for small `|h|` -/

/-- Cubic Taylor remainder for `Real.sin`: `|Real.sin u - u| ≤ |u|^3 / 6` for all `u : ℝ`. -/
lemma abs_sin_sub_le_cube (u : ℝ) : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 3 / 6 := by
    intro t ht
    -- First show `1 - t^2/2 ≤ cos t ≤ 1` by integrating `sin s ≤ s`
    have hcos_ge : ∀ s : ℝ, 0 ≤ s → 1 - s ^ 2 / 2 ≤ Real.cos s := by
      intro s hs
      have hmono : MonotoneOn (fun x => Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
        · exact (Real.differentiable_cos.sub (by fun_prop)).differentiableOn
        · intro x hx
          have hx0 : 0 ≤ x := (interior_Ici (a := (0 : ℝ)) ▸ hx).le
          have hd : deriv (fun y => Real.cos y - (1 - y ^ 2 / 2)) x = -Real.sin x + x := by
            have h1 : HasDerivAt (fun y => Real.cos y - (1 - y ^ 2 / 2)) (-Real.sin x - (0 - ((2 : ℕ) * x ^ (2 - 1) / 2))) x :=
              (Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub
                ((hasDerivAt_pow 2 x).div_const 2))
            rw [h1.deriv]; push_cast; ring
          rw [hd]; linarith [Real.sin_le hx0]
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) hs hs
      simp at h0; linarith
    have hsin_le : 0 ≤ t - Real.sin t := by linarith [Real.sin_le ht]
    have hsin_ub : t - Real.sin t ≤ t ^ 3 / 6 := by
      have hmono : MonotoneOn (fun x => x ^ 3 / 6 - (x - Real.sin x)) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact ((by fun_prop : Continuous fun x : ℝ => x ^ 3 / 6).sub
            (continuous_id.sub Real.continuous_sin)).continuousOn
        · exact ((by fun_prop : Differentiable ℝ fun x : ℝ => x ^ 3 / 6).sub
            (differentiable_id.sub Real.differentiable_sin)).differentiableOn
        · intro x hx
          have hx0 : 0 ≤ x := (interior_Ici (a := (0 : ℝ)) ▸ hx).le
          have hd : deriv (fun y => y ^ 3 / 6 - (y - Real.sin y)) x = x ^ 2 / 2 - 1 + Real.cos x := by
            have h1 : HasDerivAt (fun y => y ^ 3 / 6 - (y - Real.sin y))
                (((3 : ℕ) * x ^ (3 - 1)) / 6 - (1 - Real.cos x)) x :=
              ((hasDerivAt_pow 3 x).div_const 6).sub ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
            rw [h1.deriv]; push_cast; ring
          rw [hd]; linarith [hcos_ge x hx0]
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
      simp at h0; linarith
    exact ⟨hsin_le, hsin_ub⟩
  rcases le_total 0 u with hu | hu
  · obtain ⟨h1, h2⟩ := hnonneg u hu
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hu]; linarith
  · obtain ⟨h1, h2⟩ := hnonneg (-u) (by linarith)
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_nonneg (by linarith), abs_of_nonpos hu]
    linarith

/-- Polar representation of `gAlpha α θ` for `|θ| ≤ 1 / 100` without branch cuts:
`gAlpha α θ = r * exp(I * psi)` with `r > 0` and `|psi| ≤ 1000 * |θ|^3`. -/
lemma gAlpha_polar_small {α θ : ℝ} (hα : 1 < α) (hθ : |θ| ≤ 1 / 100) :
    ∃ r psi : ℝ, 0 < r ∧ |psi| ≤ 1000 * |θ| ^ 3 ∧
      gAlpha α θ = (r : ℂ) * Complex.exp (Complex.I * (psi : ℂ)) := by
  have hα_pos : 0 < α := by linarith
  -- Compute real and imaginary parts of `gAlpha α θ`
  have hre : (gAlpha α θ).re =
      ((α - 1) * Real.cos (2 * Real.pi * (-θ / α)) +
        Real.cos (2 * Real.pi * ((α - 1) * θ / α))) / α := by
    unfold gAlpha
    rw [eC_eq_cos_add_sin, eC_eq_cos_add_sin, Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
  have him : (gAlpha α θ).im =
      ((α - 1) * Real.sin (2 * Real.pi * (-θ / α)) +
        Real.sin (2 * Real.pi * ((α - 1) * θ / α))) / α := by
    unfold gAlpha
    rw [eC_eq_cos_add_sin, eC_eq_cos_add_sin, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, zero_add, add_zero]
  -- Show `(gAlpha α θ).re ≥ 1 / 2` using `1 - u^2 / 2 ≤ cos u`
  have hcos_lb : ∀ u : ℝ, 1 - u ^ 2 / 2 ≤ Real.cos u := by
    intro u
    have hnonneg : ∀ s : ℝ, 0 ≤ s → 1 - s ^ 2 / 2 ≤ Real.cos s := by
      intro s hs
      have hmono : MonotoneOn (fun x => Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
        · exact (Real.differentiable_cos.sub (by fun_prop)).differentiableOn
        · intro x hx
          have hx0 : 0 ≤ x := (interior_Ici (a := (0 : ℝ)) ▸ hx).le
          have h1 : HasDerivAt (fun y => Real.cos y - (1 - y ^ 2 / 2))
              (-Real.sin x - (0 - ((2 : ℕ) * x ^ (2 - 1) / 2))) x :=
            (Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
          rw [h1.deriv]; push_cast; linarith [Real.sin_le hx0]
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) hs hs
      simp at h0; linarith
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · have := hnonneg (-u) (by linarith); rwa [Real.cos_neg, neg_sq] at this
  have hpi_le : Real.pi ≤ 4 := le_trans Real.pi_lt_four.le le_rfl
  have hα_frac1 : |(-θ / α)| ≤ |θ| := by
    rw [abs_div, abs_neg, abs_of_pos hα_pos]
    exact div_le_self (abs_nonneg _) hα.le
  have hα_frac2 : |(α - 1) * θ / α| ≤ |θ| := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < α - 1), abs_of_pos hα_pos]
    have : (α - 1) * |θ| ≤ α * |θ| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact (div_le_iff₀ hα_pos).mpr (by linarith)
  have hu1_sq : (2 * Real.pi * (-θ / α)) ^ 2 ≤ 1 / 100 := by
    have h1 : |2 * Real.pi * (-θ / α)| ≤ 8 / 100 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      calc 2 * Real.pi * |-θ / α| ≤ 2 * 4 * (1 / 100) := by
            gcongr; exact le_trans hα_frac1 hθ
        _ = 8 / 100 := by norm_num
    have hsq : |2 * Real.pi * (-θ / α)| ^ 2 ≤ (8 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    linarith
  have hu2_sq : (2 * Real.pi * ((α - 1) * θ / α)) ^ 2 ≤ 1 / 100 := by
    have h1 : |2 * Real.pi * ((α - 1) * θ / α)| ≤ 8 / 100 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      calc 2 * Real.pi * |(α - 1) * θ / α| ≤ 2 * 4 * (1 / 100) := by
            gcongr; exact le_trans hα_frac2 hθ
        _ = 8 / 100 := by norm_num
    have hsq : |2 * Real.pi * ((α - 1) * θ / α)| ^ 2 ≤ (8 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    linarith
  have hre_ge : (1 / 2 : ℝ) ≤ (gAlpha α θ).re := by
    rw [hre, le_div_iff₀ hα_pos]
    have hc1 := hcos_lb (2 * Real.pi * (-θ / α))
    have hc2 := hcos_lb (2 * Real.pi * ((α - 1) * θ / α))
    have h1 : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (-θ / α)) := by linarith
    have h2 : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ((α - 1) * θ / α)) := by linarith
    have h1m : (α - 1) * (1 / 2) ≤ (α - 1) * Real.cos (2 * Real.pi * (-θ / α)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  -- Bound `|(gAlpha α θ).im| ≤ 100 * |θ|^3` via cubic cancellation of linear terms!
  have him_le : |(gAlpha α θ).im| ≤ 100 * |θ| ^ 3 := by
    let u1 : ℝ := 2 * Real.pi * (-θ / α)
    let u2 : ℝ := 2 * Real.pi * ((α - 1) * θ / α)
    have hlin : (α - 1) * u1 + u2 = 0 := by
      dsimp only [u1, u2]; field_simp [hα_pos.ne']; ring
    have hrew : (gAlpha α θ).im = ((α - 1) * (Real.sin u1 - u1) + (Real.sin u2 - u2)) / α := by
      rw [him]
      have hdiff : ((α - 1) * Real.sin u1 + Real.sin u2) / α -
          ((α - 1) * (Real.sin u1 - u1) + (Real.sin u2 - u2)) / α = ((α - 1) * u1 + u2) / α := by ring
      rw [hlin, zero_div] at hdiff
      dsimp only [u1, u2] at hdiff ⊢
      linarith
    rw [hrew, abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]
    have htri : |(α - 1) * (Real.sin u1 - u1) + (Real.sin u2 - u2)| ≤
        (α - 1) * (|u1| ^ 3 / 6) + |u2| ^ 3 / 6 := by
      calc |(α - 1) * (Real.sin u1 - u1) + (Real.sin u2 - u2)|
          ≤ |(α - 1) * (Real.sin u1 - u1)| + |Real.sin u2 - u2| := abs_add_le _ _
        _ = (α - 1) * |Real.sin u1 - u1| + |Real.sin u2 - u2| := by
            rw [abs_mul, abs_of_pos (by linarith)]
        _ ≤ (α - 1) * (|u1| ^ 3 / 6) + |u2| ^ 3 / 6 :=
            add_le_add (mul_le_mul_of_nonneg_left (abs_sin_sub_le_cube u1) (by linarith))
              (abs_sin_sub_le_cube u2)
    have hu1_cube : |u1| ^ 3 ≤ 512 * |θ| ^ 3 := by
      have h1 : |u1| ≤ 8 * |θ| := by
        dsimp only [u1]
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
        calc 2 * Real.pi * |-θ / α| ≤ 2 * 4 * |θ| := by gcongr
          _ = 8 * |θ| := by ring
      calc |u1| ^ 3 ≤ (8 * |θ|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
        _ = 512 * |θ| ^ 3 := by ring
    have hu2_cube : |u2| ^ 3 ≤ 512 * |θ| ^ 3 := by
      have h1 : |u2| ≤ 8 * |θ| := by
        dsimp only [u2]
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
        calc 2 * Real.pi * |(α - 1) * θ / α| ≤ 2 * 4 * |θ| := by gcongr
          _ = 8 * |θ| := by ring
      calc |u2| ^ 3 ≤ (8 * |θ|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
        _ = 512 * |θ| ^ 3 := by ring
    have h512 : (α - 1) * (|u1| ^ 3 / 6) + |u2| ^ 3 / 6 ≤ α * (512 / 6 * |θ| ^ 3) := by
      have hA : (α - 1) * (|u1| ^ 3 / 6) ≤ (α - 1) * (512 / 6 * |θ| ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hB : |u2| ^ 3 / 6 ≤ 512 / 6 * |θ| ^ 3 := by linarith
      linarith
    have h100 : α * (512 / 6 * |θ| ^ 3) ≤ 100 * |θ| ^ 3 * α := by
      have hθ3_nn : 0 ≤ |θ| ^ 3 := by positivity
      have hle : 512 / 6 * |θ| ^ 3 ≤ 100 * |θ| ^ 3 := by linarith
      calc α * (512 / 6 * |θ| ^ 3) ≤ α * (100 * |θ| ^ 3) := mul_le_mul_of_nonneg_left hle hα_pos.le
        _ = 100 * |θ| ^ 3 * α := by ring
    exact le_trans htri (le_trans h512 h100)
  -- Construct `r = ‖gAlpha α θ‖` and `φ = arctan(im / re)`
  let z := gAlpha α θ
  have hre_pos : 0 < z.re := by linarith
  have hr_pos : 0 < ‖z‖ := by
    have : z.re ≤ ‖z‖ := Complex.re_le_norm z
    linarith
  let psi : ℝ := Real.arctan (z.im / z.re)
  refine ⟨‖z‖, psi, hr_pos, ?_, ?_⟩
  · -- `|arctan(im / re)| ≤ |im / re| ≤ 2 * 100 * |θ|^3 ≤ 1000 * |θ|^3`
    have harctan : |psi| ≤ |z.im / z.re| := by
      dsimp only [psi]
      have hpos : ∀ t : ℝ, 0 ≤ t → Real.arctan t ≤ t := fun t ht => by
        have hmono : MonotoneOn (fun x => x - Real.arctan x) (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact (continuous_id.sub Real.continuous_arctan).continuousOn
          · exact (differentiable_id.sub Real.differentiable_arctan).differentiableOn
          · intro x _
            have h1 : HasDerivAt (fun y => y - Real.arctan y) (1 - 1 / (1 + x ^ 2)) x :=
              (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
            rw [h1.deriv]
            have : 1 / (1 + x ^ 2) ≤ (1 : ℝ) := div_le_one_of_le₀ (by nlinarith) (by positivity)
            linarith
        have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
        simp at h0; linarith
      rcases le_total 0 (z.im / z.re) with ht | ht
      · rw [abs_of_nonneg (Real.arctan_nonneg.mpr ht), abs_of_nonneg ht]
        exact hpos _ ht
      · have harc_le : Real.arctan (z.im / z.re) ≤ 0 := by
          rw [← Real.arctan_zero]; exact Real.arctan_mono ht
        rw [abs_of_nonpos harc_le, abs_of_nonpos ht]
        have := hpos (-(z.im / z.re)) (by linarith)
        rw [Real.arctan_neg] at this; linarith
    have hdiv : |z.im / z.re| ≤ 2 * |z.im| := by
      rw [abs_div, abs_of_pos hre_pos, div_le_iff₀ hre_pos]
      calc |z.im| = (2 * |z.im|) * (1 / 2) := by ring
        _ ≤ (2 * |z.im|) * z.re := mul_le_mul_of_nonneg_left hre_ge (by positivity)
    have hθ3 : 0 ≤ |θ| ^ 3 := by positivity
    linarith
  · -- `z = ‖z‖ * exp(I * psi)`
    rw [mul_comm Complex.I (psi : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp only [psi]
    rw [Real.cos_arctan, Real.sin_arctan]
    have hsq : Real.sqrt (1 + (z.im / z.re) ^ 2) = ‖z‖ / z.re := by
      have h1 : 1 + (z.im / z.re) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.re ^ 2 := by
        field_simp [hre_pos.ne']
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hre_pos.le]
      have hnorm : Real.sqrt (z.re ^ 2 + z.im ^ 2) = ‖z‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
      rw [hnorm]
    rw [hsq]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
      field_simp [hr_pos.ne', hre_pos.ne']; rfl
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one]
      field_simp [hr_pos.ne', hre_pos.ne']; dsimp only [z]; ring

/-- Positivity of `(fTerm D α h).re` whenever `|h| / d ≤ 1/100` for all `d ∈ D` and
`1000 * |h|^3 * ∑_{d ∈ D} d^{-3} < π / 2`. -/
theorem fTerm_re_pos (D : Finset ℕ) {α : ℝ} (hα : 1 < α) (h : ℤ)
    (hsmall : ∀ d ∈ D, |(h : ℝ) / (d : ℝ)| ≤ 1 / 100)
    (hsum : 1000 * |(h : ℝ)| ^ 3 * ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 3 < Real.pi / 2)
    (hD_pos : ∀ d ∈ D, 0 < d) :
    0 < (fTerm D α h).re := by
  have hpolar : ∀ d ∈ D, ∃ r psi : ℝ, 0 < r ∧ |psi| ≤ 1000 * |(h : ℝ) / (d : ℝ)| ^ 3 ∧
      gAlpha α ((h : ℝ) / (d : ℝ)) = (r : ℂ) * Complex.exp (Complex.I * (psi : ℂ)) :=
    fun d hd => gAlpha_polar_small hα (hsmall d hd)
  choose r psi hr_pos hpsi_le hg_eq using hpolar
  have hprod_eq : fTerm D α h =
      ((∏ d ∈ D.attach, r d.1 d.2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((∑ d ∈ D.attach, psi d.1 d.2 : ℝ) : ℂ)) := by
    unfold fTerm
    rw [← Finset.prod_attach D (fun d => gAlpha α ((h : ℝ) / (d : ℝ)))]
    have hstep : ∏ d ∈ D.attach, gAlpha α ((h : ℝ) / (d.1 : ℝ)) =
        ∏ d ∈ D.attach, ((r d.1 d.2 : ℂ) * Complex.exp (Complex.I * (psi d.1 d.2 : ℂ))) :=
      Finset.prod_congr rfl fun d _ => hg_eq d.1 d.2
    rw [hstep, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum]
    push_cast; rfl
  rw [hprod_eq, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  refine mul_pos (Finset.prod_pos fun d _ => hr_pos d.1 d.2) ?_
  apply Real.cos_pos_of_mem_Ioo
  have habs_sum : |∑ d ∈ D.attach, psi d.1 d.2| < Real.pi / 2 := by
    calc |∑ d ∈ D.attach, psi d.1 d.2|
        ≤ ∑ d ∈ D.attach, |psi d.1 d.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D.attach, 1000 * |(h : ℝ) / (d.1 : ℝ)| ^ 3 :=
          Finset.sum_le_sum fun d _ => hpsi_le d.1 d.2
      _ = 1000 * |(h : ℝ)| ^ 3 * ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 3 := by
          rw [← Finset.sum_attach D (fun d => (1 : ℝ) / (d : ℝ) ^ 3), Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          have hd_pos : (0 : ℝ) < (d.1 : ℝ) := Nat.cast_pos.mpr (hD_pos d.1 d.2)
          rw [abs_div, abs_of_pos hd_pos, div_pow]
          ring
      _ < Real.pi / 2 := hsum
  exact abs_lt.mp habs_sum

end JSP000264
