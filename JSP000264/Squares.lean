import JSP000264.Chebyshev
import JSP000264.CircleThreshold

open Filter Set Finset Nat Real
open scoped Real Nat

namespace JSP000264

/-! ### Elementary helper lemmas for squares > 1 (Larsen 2026, Theorem 6) -/

/-- Smoothness predicate: every prime factor of `n` is `≤ N`. -/
def IsSmooth (N n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ N

lemma isSmooth_one (N : ℕ) : IsSmooth N 1 := by
  intro p hp hdvd; exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one

lemma isSmooth_mul {N a b : ℕ} (ha : IsSmooth N a) (hb : IsSmooth N b) : IsSmooth N (a * b) := by
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact ha p hp h
  · exact hb p hp h

lemma isSmooth_pow {N a k : ℕ} (ha : IsSmooth N a) : IsSmooth N (a ^ k) := by
  intro p hp hdvd; exact ha p hp (hp.dvd_of_dvd_pow hdvd)

/-- Every positive `j` factors as `j = b * q` with `b` `N`-smooth and every prime dividing `q` strictly `> N`. -/
lemma exists_smooth_rough_factor (N : ℕ) : ∀ j : ℕ, 0 < j →
    ∃ b q : ℕ, 0 < b ∧ 0 < q ∧ j = b * q ∧ IsSmooth N b ∧ (∀ p : ℕ, p.Prime → p ∣ q → N < p) := by
  intro j hj
  induction j using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1
      exact ⟨1, 1, one_pos, one_pos, by ring, isSmooth_one N, fun p hp hdvd => absurd (Nat.dvd_one.mp hdvd) hp.ne_one⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hdvd : p ∣ n := Nat.minFac_dvd n
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hj hdvd) hp.pos
      have hdiv_lt : n / p < n := Nat.div_lt_self hj hp.one_lt
      obtain ⟨b, q, hb, hq, hmul, hbs, hqr⟩ := ih (n / p) hdiv_lt hdiv_pos
      have hneq : n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
      by_cases hpN : p ≤ N
      · refine ⟨p * b, q, Nat.mul_pos hp.pos hb, hq, by rw [hneq, hmul]; ring, ?_, hqr⟩
        refine isSmooth_mul ?_ hbs
        intro r hr hrp
        have : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
        omega
      · refine ⟨b, p * q, hb, Nat.mul_pos hp.pos hq, by rw [hneq, hmul]; ring, hbs, ?_⟩
        intro r hr hrpq
        rcases hr.dvd_mul.mp hrpq with hrp | hrq
        · have : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
          omega
        · exact hqr r hr hrq

/-- Lower telescoping bound on tail of inverse squares:
for `1 ≤ d` and `d < M`, `1 / (d + 1) - 1 / (M + 1) ≤ ∑_{j ∈ Ioc d M} 1 / j^2`. -/
lemma sum_inv_sq_Ioc_ge {d M : ℕ} (hd : 1 ≤ d) (hM : d < M) :
    (1 : ℝ) / ((d + 1 : ℕ) : ℝ) - (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Ioc d M, (1 : ℝ) / (j : ℝ) ^ 2 := by
  have hterm : ∀ j ∈ Finset.Ioc d M,
      (1 : ℝ) / (j : ℝ) - (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (j : ℝ) ^ 2 := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    have hj1 : 1 ≤ j := by omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ hj_pos.ne' hj1_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith
  have htele : ∀ M' : ℕ, d < M' →
      ∑ j ∈ Finset.Ioc d M', ((1 : ℝ) / (j : ℝ) - (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
        (1 : ℝ) / ((d + 1 : ℕ) : ℝ) - (1 : ℝ) / ((M' + 1 : ℕ) : ℝ) := by
    intro M' hM'
    induction M', hM' using Nat.le_induction with
    | base =>
      rw [show Finset.Ioc d (d + 1) = {d + 1} by ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega]
      simp
    | succ k hk ih =>
      rw [show Finset.Ioc d (k + 1) = insert (k + 1) (Finset.Ioc d k) by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
      ring
  rw [← htele M hM]
  exact Finset.sum_le_sum hterm

/-- Upper telescoping bound: `∑_{k ∈ Icc 1 M} 1 / k^2 ≤ 2`. -/
lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · have hinv : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ r hr ihr =>
        rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ hr_pos.ne' hr1_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; nlinarith
        linarith
    have h1 := hinv M (Nat.pos_of_ne_zero hM0)
    have h2 : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

/-- Any finite set of squares `> 1` has `w F < 1`. -/
lemma w_lt_one_of_squares_gt_one {F : Finset ℕ} (hF : ∀ n ∈ F, IsSquare n ∧ 1 < n) :
    w F < 1 := by
  by_cases hne : F.Nonempty
  · let K := F.sup Nat.sqrt
    have hsub : F ⊆ (Finset.Icc 2 K).image (fun j => j ^ 2) := by
      intro n hn
      rcases hF n hn with ⟨⟨k, rfl⟩, hgt1⟩
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, by ring⟩
      have hsq : Nat.sqrt (k * k) = k := Nat.sqrt_eq k
      have hle := Finset.le_sup (f := Nat.sqrt) hn
      omega
    have h1 : w F ≤ w ((Finset.Icc 2 K).image (fun j => j ^ 2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hinj : Set.InjOn (fun j : ℕ => j ^ 2) (Finset.Icc 2 K : Set ℕ) := fun a _ b _ h => by nlinarith
    have h2 : w ((Finset.Icc 2 K).image (fun j => j ^ 2)) =
        ∑ j ∈ Finset.Icc 2 K, (1 : ℝ) / (j : ℝ) ^ 2 := by
      unfold w
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
    have h3 : ∑ j ∈ Finset.Icc 2 K, (1 : ℝ) / (j : ℝ) ^ 2 < 1 := by
      rcases lt_or_ge K 2 with hK | hK
      · rw [Finset.Icc_eq_empty (by omega)]; norm_num
      · have hinv : ∀ n : ℕ, 2 ≤ n → ∑ j ∈ Finset.Icc 2 n, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 - 1 / (n : ℝ) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ r hr ihr =>
            rw [show Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
            have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
            have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
              rw [div_sub_div _ _ hr_pos.ne' hr1_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
              push_cast; nlinarith
            linarith
        have hK_pos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
        linarith [hinv K hK]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp [w]

/-! ### Peeling Recursion Lemma (Larsen 2026, page 8) -/

/-- Sum of `1 / d^2` over a list of natural numbers (defined cleanly to avoid do-notation elaboration). -/
noncomputable def listInvSqSum : List ℕ → ℝ
  | [] => 0
  | d :: l => (1 : ℝ) / (d : ℝ) ^ 2 + listInvSqSum l

lemma listInvSqSum_append (l1 l2 : List ℕ) :
    listInvSqSum (l1 ++ l2) = listInvSqSum l1 + listInvSqSum l2 := by
  induction l1 with
  | nil => simp [listInvSqSum]
  | cons a t ih => simp [listInvSqSum, ih, add_assoc]

lemma listInvSqSum_eq_w_image (l : List ℕ) (hnd : l.Nodup) :
    listInvSqSum l = w (l.toFinset.image (fun d => d ^ 2)) := by
  induction l with
  | nil => simp [listInvSqSum, w]
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have hnot : a ^ 2 ∉ t.toFinset.image (fun d => d ^ 2) := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨b, hb, hba⟩
      have heq : b = a := by nlinarith
      exact hnd.1 (heq ▸ List.mem_toFinset.mp hb)
    have himg : (a :: t).toFinset.image (fun d => d ^ 2) =
        insert (a ^ 2) (t.toFinset.image (fun d => d ^ 2)) := by
      rw [List.toFinset_cons, Finset.image_insert]
    rw [himg, listInvSqSum, ih hnd.2]
    unfold w
    rw [Finset.sum_insert hnot]
    push_cast; rfl

/-- Larsen's peeling recursion on a nodup list `ds` of naturals `≥ 2`. -/
lemma peeling_recursion (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (ds : List ℕ) (hds_ge2 : ∀ d ∈ ds, 2 ≤ d) (hds_nodup : ds.Nodup)
    (a0 b0 : ℝ) (hb0 : 0 < b0) (hab0 : (1 + ε / 8) * b0 < a0)
    (htail : ∀ k : ℕ, (hk : k < ds.length) →
      (1 - ε ^ 2) * (1 + ε) ^ 2 / ((ds[k] : ℝ) ^ 2) ≤
        a0 - listInvSqSum (ds.take (k + 1))) :
    ∃ (a_end b_end : ℝ) (S : Finset ℕ),
      S ⊆ ds.toFinset.image (fun d => d ^ 2) ∧
      a_end = a0 - listInvSqSum ds ∧
      b_end = b0 - w S ∧
      0 < b_end ∧
      (1 + ε / 8) * b_end < a_end ∧
      a_end ≤ max (a0 / b0) (2 / ε) * b_end := by
  have h1me_pos : 0 < 1 - ε := by linarith
  have h1pe8_pos : 0 < 1 + ε / 8 := by linarith
  have hkey_ineq : (1 + ε / 8) / (1 - ε) < (1 - ε ^ 2) * (1 + ε) ^ 2 := by
    rw [div_lt_iff₀ h1me_pos]
    have hpoly : (1 - ε ^ 2) * (1 + ε) ^ 2 * (1 - ε) - (1 + ε / 8) =
        ε * (7 / 8 - 2 * ε - 2 * ε ^ 2 + ε ^ 3 + ε ^ 4) := by ring
    have hpos : 0 < 7 / 8 - 2 * ε - 2 * ε ^ 2 + ε ^ 3 + ε ^ 4 := by
      have hε2 : ε ^ 2 ≤ 1 / 100 := by nlinarith
      have hε3 : 0 ≤ ε ^ 3 := by positivity
      have hε4 : 0 ≤ ε ^ 4 := by positivity
      linarith
    have := mul_pos hε0 hpos
    linarith
  have hprefix : ∀ k : ℕ, k ≤ ds.length →
      ∃ (ak bk : ℝ) (Sk : Finset ℕ),
        Sk ⊆ (ds.take k).toFinset.image (fun d => d ^ 2) ∧
        ak = a0 - listInvSqSum (ds.take k) ∧
        bk = b0 - w Sk ∧
        0 < bk ∧
        (1 + ε / 8) * bk < ak ∧
        ak ≤ max (a0 / b0) (2 / ε) * bk := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨a0, b0, ∅, by simp, by simp [listInvSqSum], by simp [w], hb0, hab0, ?_⟩
      have hle : a0 / b0 ≤ max (a0 / b0) (2 / ε) := le_max_left _ _
      have := mul_le_mul_of_nonneg_right hle hb0.le
      rwa [div_mul_cancel₀ _ hb0.ne'] at this
    | succ m ih =>
      have hm : m < ds.length := by omega
      obtain ⟨am, bm, Sm, hSm_sub, ham, hbm, hbm_pos, habm, hratio_m⟩ := ih (by omega)
      let d := ds[m]
      have hd_ge2 : 2 ≤ d := hds_ge2 d (List.getElem_mem hm)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have htake_succ : ds.take (m + 1) = ds.take m ++ [d] := List.take_succ_eq_append_getElem hm
      let a' := am - 1 / (d : ℝ) ^ 2
      have ha'_eq : a' = a0 - listInvSqSum (ds.take (m + 1)) := by
        dsimp only [a']; rw [ham, htake_succ, listInvSqSum_append]
        simp [listInvSqSum, d]; ring
      have hd2_not_Sm : d ^ 2 ∉ Sm := by
        intro hmem
        rcases Finset.mem_image.mp (hSm_sub hmem) with ⟨x, hx, hxeq⟩
        have hxd : x = d := by nlinarith
        subst hxd
        rw [List.mem_toFinset] at hx
        have hnodup_take := hds_nodup.sublist (List.take_sublist (m + 1) ds)
        rw [htake_succ, List.nodup_append] at hnodup_take
        exact hnodup_take.2.2 d hx d (List.mem_singleton_self d) rfl
      by_cases hcond : a' / (1 + ε / 8) ≤ bm
      · let b' := bm - 1 / (d : ℝ) ^ 2
        let S' := insert (d ^ 2) Sm
        have hS'_sub : S' ⊆ (ds.take (m + 1)).toFinset.image (fun x => x ^ 2) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hySm
          · exact Finset.mem_image.mpr ⟨d, List.mem_toFinset.mpr (by rw [htake_succ]; simp), rfl⟩
          · rcases Finset.mem_image.mp (hSm_sub hySm) with ⟨x, hx, rfl⟩
            exact Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr (by
              rw [htake_succ]; exact List.mem_append_left _ (List.mem_toFinset.mp hx)), rfl⟩
        have hb'_eq : b' = b0 - w S' := by
          dsimp only [b', S']
          rw [hbm]; unfold w; rw [Finset.sum_insert hd2_not_Sm]
          push_cast; ring
        have ha'_le_bm : a' ≤ (1 + ε / 8) * bm := by
          have := (div_le_iff₀ h1pe8_pos).mp hcond; linarith
        have hb'_gt : ε * bm < b' := by
          by_contra hle; push Not at hle
          have hbm_le : bm ≤ 1 / ((1 - ε) * (d : ℝ) ^ 2) := by
            have h1 : (1 - ε) * bm ≤ 1 / (d : ℝ) ^ 2 := by dsimp only [b'] at hle; linarith
            rw [le_div_iff₀ (by positivity)]
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (d : ℝ) ^ 2)
            have h3 : (1 / (d : ℝ) ^ 2) * (d : ℝ) ^ 2 = 1 := by field_simp [hd_pos.ne']
            linarith
          have ha'_le : a' ≤ (1 + ε / 8) / ((1 - ε) * (d : ℝ) ^ 2) := by
            have h2 := mul_le_mul_of_nonneg_left hbm_le h1pe8_pos.le
            have h3 : (1 + ε / 8) * (1 / ((1 - ε) * (d : ℝ) ^ 2)) =
                (1 + ε / 8) / ((1 - ε) * (d : ℝ) ^ 2) := by ring
            linarith
          have ha'_ge := htail m hm
          rw [← ha'_eq] at ha'_ge
          have hstrict : (1 + ε / 8) / ((1 - ε) * (d : ℝ) ^ 2) <
              (1 - ε ^ 2) * (1 + ε) ^ 2 / (d : ℝ) ^ 2 := by
            have hrew : (1 + ε / 8) / ((1 - ε) * (d : ℝ) ^ 2) =
                ((1 + ε / 8) / (1 - ε)) / (d : ℝ) ^ 2 := by rw [div_div]
            rw [hrew]
            exact div_lt_div_of_pos_right hkey_ineq (by positivity)
          linarith
        have hb'_pos : 0 < b' := lt_trans (mul_pos hε0 hbm_pos) hb'_gt
        have hab' : (1 + ε / 8) * b' < a' := by
          have hrew : a' - (1 + ε / 8) * b' = (am - (1 + ε / 8) * bm) + (ε / 8) * (1 / (d : ℝ) ^ 2) := by
            dsimp only [a', b']; ring
          have hpos2 : 0 < (ε / 8) * (1 / (d : ℝ) ^ 2) := by positivity
          linarith
        have hratio' : a' ≤ max (a0 / b0) (2 / ε) * b' := by
          have h2 : (1 + ε / 8) * bm ≤ 2 * bm := mul_le_mul_of_nonneg_right (by linarith) hbm_pos.le
          have h3 : 2 * bm ≤ (2 / ε) * b' := by
            have hmul := mul_le_mul_of_nonneg_left hb'_gt.le (by positivity : 0 ≤ 2 / ε)
            have hrew : (2 / ε) * (ε * bm) = 2 * bm := by field_simp [hε0.ne']
            linarith
          have h4 : (2 / ε) * b' ≤ max (a0 / b0) (2 / ε) * b' :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hb'_pos.le
          linarith
        exact ⟨a', b', S', hS'_sub, ha'_eq, hb'_eq, hb'_pos, hab', hratio'⟩
      · push Not at hcond
        have hSm_sub' : Sm ⊆ (ds.take (m + 1)).toFinset.image (fun x => x ^ 2) := by
          intro y hy
          rcases Finset.mem_image.mp (hSm_sub hy) with ⟨x, hx, rfl⟩
          exact Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr (by
            rw [htake_succ]; exact List.mem_append_left _ (List.mem_toFinset.mp hx)), rfl⟩
        have hab' : (1 + ε / 8) * bm < a' := by
          have := (lt_div_iff₀ h1pe8_pos).mp hcond; linarith
        have hratio' : a' ≤ max (a0 / b0) (2 / ε) * bm := by
          have hnn : (0 : ℝ) ≤ 1 / (d : ℝ) ^ 2 := by positivity
          have : a' ≤ am := by dsimp only [a']; linarith
          linarith
        exact ⟨a', bm, Sm, hSm_sub', ha'_eq, hbm, hbm_pos, hab', hratio'⟩
  simpa [List.take_length] using hprefix ds.length le_rfl

/-! ### Modular Construction Helpers for Squares (fast compilation, zero `whnf` blowup) -/

/-- Prime-square dyadic block `Q_i = {p^2 : p prime, 2^i * N < p ≤ 2^(i+1) * N}`. -/
def sqQ (N : ℕ) (i : Fin N) : Finset ℕ :=
  ((Finset.Ioc (2 ^ i.1 * N) (2 * (2 ^ i.1 * N))).filter Nat.Prime).image (fun p => p ^ 2)

/-- Smooth squares `< (N * 2^N)^2`. -/
noncomputable def sqB (N : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.Icc 1 (N * 2 ^ N - 1)).filter (IsSmooth N)).image (fun m => m ^ 2)

/-- Product set `Z = B · Div(Q)` for squares. -/
noncomputable def sqZ (N : ℕ) : Finset ℕ :=
  (sqB N ×ˢ (Finset.univ.biUnion (sqQ N)).powerset).image (fun p => p.1 * ∏ q ∈ p.2, q)

/-- Exceptional small squares `E = {b ∈ sqB N | b < N^4}`. -/
noncomputable def sqE (N : ℕ) : Finset ℕ := (sqB N).filter (· < N ^ 4)

/-- Main denominator set `D = sqZ N \ sqE N`. -/
noncomputable def sqD (N : ℕ) : Finset ℕ := sqZ N \ sqE N

lemma sqQ_prime {N : ℕ} (hN : 4096 ≤ N) {q : ℕ} (hq : q ∈ Finset.univ.biUnion (sqQ N)) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p < N * 2 ^ N ∧ q = p ^ 2 := by
  rw [Finset.mem_biUnion] at hq
  rcases hq with ⟨i, _, hqi⟩
  rcases Finset.mem_image.mp hqi with ⟨p, hp, rfl⟩
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  have hxge : 4096 ≤ 2 ^ i.1 * N := le_trans hN (Nat.le_mul_of_pos_left N (pow_pos two_pos i.1))
  have hp_lt : p < 2 * (2 ^ i.1 * N) := by
    rcases lt_or_eq_of_le hp.1.2 with hlt | heq
    · exact hlt
    · exfalso
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp (heq ▸ dvd_mul_right 2 _) |>.symm
      omega
  have hN_le : N ≤ 2 ^ i.1 * N := Nat.le_mul_of_pos_left N (pow_pos two_pos i.1)
  have hhi : 2 * (2 ^ i.1 * N) ≤ N * 2 ^ N := by
    have : 2 * (2 ^ i.1 * N) = N * 2 ^ (i.1 + 1) := by ring
    rw [this]; exact Nat.mul_le_mul_left N (Nat.pow_le_pow_right two_pos i.2)
  exact ⟨p, hp.2, by omega, by omega, rfl⟩

lemma prime_sq_mem_sqQ {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (hp : p.Prime) (hp_lo : N < p) (hp_hi : p < N * 2 ^ N) :
    p ^ 2 ∈ Finset.univ.biUnion (sqQ N) := by
  have hex : ∃ k : ℕ, k < N ∧ p ≤ 2 ^ (k + 1) * N := by
    refine ⟨N - 1, by omega, ?_⟩
    rw [show N - 1 + 1 = N by omega, mul_comm]; omega
  classical
  let k := Nat.find hex
  obtain ⟨hk_lt, hk_le⟩ := Nat.find_spec hex
  have hk_gt : 2 ^ k * N < p := by
    rcases eq_or_ne k 0 with h0 | hne
    · simpa [h0] using hp_lo
    · have hnot := Nat.find_min hex (by omega : k - 1 < k)
      push Not at hnot
      have h1 := hnot (by omega)
      rwa [show k - 1 + 1 = k by omega] at h1
  exact Finset.mem_biUnion.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk_gt, by
      rw [show 2 * (2 ^ k * N) = 2 ^ (k + 1) * N by ring]; exact hk_le⟩, hp⟩, rfl⟩⟩

/-- Missing-squares bound: `w (S_all \ Z_gt1) ≤ 8 / N^3`. -/
lemma sq_delta_le {N : ℕ} (hN : 4096 ≤ N) :
    w (((Finset.Icc 2 (N * 2 ^ N - 1)).image (fun j => j ^ 2)) \ ((sqZ N).erase 1)) ≤
      8 / (N : ℝ) ^ 3 := by
  classical
  let M_lim := N * 2 ^ N - 1
  let S_all := (Finset.Icc 2 M_lim).image (fun j => j ^ 2)
  let Z_gt1 := (sqZ N).erase 1
  let BadPairs : Finset (ℕ × ℕ) :=
    ((Finset.Ioc N M_lim).filter Nat.Prime) ×ˢ (Finset.Icc 1 M_lim)
  have hsub_img : S_all \ Z_gt1 ⊆ BadPairs.image (fun pk => (pk.1 ^ 2 * pk.2) ^ 2) := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    rcases Finset.mem_image.mp hn.1 with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    obtain ⟨b, q, hb_pos, hq_pos, hjbq, hb_sm, hq_rgh⟩ := exists_smooth_rough_factor N j (by omega)
    have hnot_sqf : ¬ Squarefree q := by
      intro hsqf
      have hq_prod : q = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsqf).symm
      have hS_sub : q.primeFactors.image (fun p => p ^ 2) ⊆ Finset.univ.biUnion (sqQ N) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hp_le : p ≤ j := Nat.le_of_dvd (by omega) (hjbq ▸ dvd_mul_of_dvd_right hp_dvd b)
        exact prime_sq_mem_sqQ (by omega) hp_pr (hq_rgh p hp_pr hp_dvd) (by omega)
      have hb_le : b ≤ M_lim := le_trans (Nat.le_of_dvd (by omega) (hjbq ▸ dvd_mul_right b q)) hj.2
      have hb2_mem : b ^ 2 ∈ sqB N := by
        unfold sqB; exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩, hb_sm⟩, rfl⟩
      have hq2_eq : q ^ 2 = ∏ r ∈ q.primeFactors.image (fun p => p ^ 2), r := by
        rw [Finset.prod_image (fun a _ b _ h => by nlinarith)]
        conv_lhs => rw [hq_prod, ← Finset.prod_pow]
      have hj2_memZ : j ^ 2 ∈ sqZ N := by
        unfold sqZ; rw [Finset.mem_image]
        refine ⟨(b ^ 2, q.primeFactors.image (fun p => p ^ 2)),
          Finset.mem_product.mpr ⟨hb2_mem, Finset.mem_powerset.mpr hS_sub⟩, ?_⟩
        rw [← hq2_eq, hjbq, mul_pow]
      exact hn.2 (Finset.mem_erase.mpr ⟨by nlinarith, hj2_memZ⟩)
    rw [Nat.squarefree_iff_prime_squarefree] at hnot_sqf
    push Not at hnot_sqf
    obtain ⟨p, hp, hp2_dvd⟩ := hnot_sqf
    have hp_gt : N < p := hq_rgh p hp (dvd_trans (dvd_mul_right p p) hp2_dvd)
    have hp2_dvd_j : p ^ 2 ∣ j := by rw [sq]; exact hjbq ▸ dvd_mul_of_dvd_right hp2_dvd b
    rcases hp2_dvd_j with ⟨k, hjk⟩
    have hk_pos : 1 ≤ k := by by_contra h0; push Not at h0; interval_cases k; simp at hjk; omega
    have hk_le : k ≤ M_lim := by have := Nat.le_mul_of_pos_left k (pow_pos hp.pos 2); omega
    have hp_le : p ≤ M_lim := by
      have := le_trans (Nat.le_self_pow (by omega : 2 ≠ 0) p) (Nat.le_mul_of_pos_right (p ^ 2) hk_pos)
      omega
    exact Finset.mem_image.mpr ⟨(p, k),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_le⟩, hp⟩,
        Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩, by rw [hjk]⟩
  have h1 : w (S_all \ Z_gt1) ≤ ∑ pk ∈ BadPairs, (1 : ℝ) / (((pk.1 ^ 2 * pk.2) ^ 2 : ℕ) : ℝ) := by
    calc w (S_all \ Z_gt1)
        ≤ w (BadPairs.image (fun pk => (pk.1 ^ 2 * pk.2) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
      _ ≤ ∑ pk ∈ BadPairs, (1 : ℝ) / (((pk.1 ^ 2 * pk.2) ^ 2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
  have h2 : ∑ pk ∈ BadPairs, (1 : ℝ) / (((pk.1 ^ 2 * pk.2) ^ 2 : ℕ) : ℝ) =
      (∑ p ∈ (Finset.Ioc N M_lim).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 4) *
        (∑ k ∈ Finset.Icc 1 M_lim, (1 : ℝ) / (k : ℝ) ^ 2) := by
    dsimp only [BadPairs]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  have h3 : ∑ p ∈ (Finset.Ioc N M_lim).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 4 ≤ 4 / (N : ℝ) ^ 3 := by
    have hstep : ∀ p ∈ (Finset.Ioc N M_lim).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ^ 4 ≤ (1 / (N : ℝ)) * ((1 : ℝ) / (p : ℝ) ^ 3) := by
      intro p hp
      have hpN : N < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      calc (1 : ℝ) / (p : ℝ) ^ 4 = (1 / (p : ℝ)) * (1 / (p : ℝ) ^ 3) := by ring
        _ ≤ (1 / (N : ℝ)) * (1 / (p : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hN_pos (by exact_mod_cast hpN.le)) (by positivity)
    have hcube := sum_inv_cube_le_four_div_sq ((Finset.Ioc N M_lim).filter Nat.Prime) (M := N)
      (by omega) (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le)
    calc ∑ p ∈ (Finset.Ioc N M_lim).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 4
        ≤ ∑ p ∈ (Finset.Ioc N M_lim).filter Nat.Prime, (1 / (N : ℝ)) * ((1 : ℝ) / (p : ℝ) ^ 3) :=
          Finset.sum_le_sum hstep
      _ = (1 / (N : ℝ)) * ∑ p ∈ (Finset.Ioc N M_lim).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 3 := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (N : ℝ)) * (4 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = 4 / (N : ℝ) ^ 3 := by ring
  have h4 := sum_inv_sq_Icc_le_two M_lim
  have hmul := mul_le_mul h3 h4 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  calc w (S_all \ Z_gt1)
      ≤ ∑ pk ∈ BadPairs, (1 : ℝ) / (((pk.1 ^ 2 * pk.2) ^ 2 : ℕ) : ℝ) := h1
    _ = (∑ p ∈ (Finset.Ioc N M_lim).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 4) *
          (∑ k ∈ Finset.Icc 1 M_lim, (1 : ℝ) / (k : ℝ) ^ 2) := h2
    _ ≤ (4 / (N : ℝ) ^ 3) * 2 := hmul
    _ = 8 / (N : ℝ) ^ 3 := by ring

/-- Numeric threshold constant for `sq_hyp3` (kept as a definition so `linarith` never expands `194560^4`). -/
def sqHypBound : ℝ := 24 * (194560 : ℝ) ^ 4

/-- Hypothesis 3 for `D_set = sqZ N \ E_set` (isolated cleanly from large `let` contexts). -/
lemma sq_hyp3 {N : ℕ} (hN_4096 : 4096 ≤ N) (hN_hyp : sqHypBound ≤ (N : ℝ))
    (D_set : Finset ℕ) (hQ_sub_D : Finset.univ.biUnion (sqQ N) ⊆ D_set)
    {h : ℤ} (hlo : ((N ^ 2 : ℕ) : ℤ) ≤ 2 * |h|) (hhi : |h| ≤ ((N ^ 2 : ℕ) : ℤ) ^ 18) :
    (Nat.sqrt N : ℝ) ≤ ∑ d ∈ D_set, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
  have habs_eq : |h| = (h.natAbs : ℤ) := (Int.natCast_natAbs h).symm
  rw [habs_eq] at hlo hhi
  set u := Nat.sqrt (2 * h.natAbs)
  have hu_ge_N : N ≤ u := by
    apply Nat.le_sqrt.mpr
    have : N ^ 2 ≤ 2 * h.natAbs := by exact_mod_cast hlo
    nlinarith
  have hu_le : u ≤ 2 * N ^ 18 := by
    have h1 : h.natAbs ≤ (N ^ 2) ^ 18 := by exact_mod_cast hhi
    have h2 : 2 * h.natAbs ≤ (2 * N ^ 18) ^ 2 := by
      have : (N ^ 2) ^ 18 = (N ^ 18) ^ 2 := by ring
      nlinarith
    exact le_trans (Nat.sqrt_le_sqrt h2) (by rw [sq, Nat.sqrt_eq])
  have h2u_lt : 2 * (u + 1) < N * 2 ^ N := by
    have hstep17 : ∀ m : ℕ, 200 ≤ m → (m + 1) ^ 17 ≤ 2 * m ^ 17 := by
      intro m hm
      have hbase : 200 * (m + 1) ≤ 201 * m := by omega
      have hpow17 : (200 * (m + 1)) ^ 17 ≤ (201 * m) ^ 17 := Nat.pow_le_pow_left hbase 17
      rw [mul_pow, mul_pow] at hpow17
      have hnum : 201 ^ 17 ≤ 2 * 200 ^ 17 := by norm_num
      have hmul : 200 ^ 17 * (m + 1) ^ 17 ≤ 200 ^ 17 * (2 * m ^ 17) :=
        le_trans hpow17 (by calc 201 ^ 17 * m ^ 17 ≤ (2 * 200 ^ 17) * m ^ 17 := Nat.mul_le_mul_right _ hnum
          _ = 200 ^ 17 * (2 * m ^ 17) := by ring)
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have h10N_all : ∀ n : ℕ, 200 ≤ n → 10 * n ^ 17 < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have h1 : 10 < 2 ^ 4 := by norm_num
        have h2 : 200 ^ 17 ≤ (2 ^ 8) ^ 17 := Nat.pow_le_pow_left (by norm_num) 17
        calc 10 * 200 ^ 17 < 2 ^ 4 * (2 ^ 8) ^ 17 := by
              exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (Nat.mul_le_mul_left _ h2)
          _ = 2 ^ 140 := by rw [← pow_mul, ← pow_add]
          _ ≤ 2 ^ 200 := Nat.pow_le_pow_right two_pos (by omega)
      | succ m hm ihm =>
        calc 10 * (m + 1) ^ 17
            ≤ 10 * (2 * m ^ 17) := Nat.mul_le_mul_left 10 (hstep17 m hm)
          _ = 2 * (10 * m ^ 17) := by ring
          _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ihm two_pos
          _ = 2 ^ (m + 1) := (_root_.pow_succ' 2 m).symm
    have h10N : 10 * N ^ 17 < 2 ^ N := h10N_all N (by omega)
    have hN18_pos : 1 ≤ N ^ 18 := one_le_pow₀ (by omega)
    have h1 : 2 * (u + 1) ≤ 10 * N ^ 18 := by linarith
    have h2 : 10 * N ^ 18 < N * 2 ^ N := by
      calc 10 * N ^ 18 = N * (10 * N ^ 17) := by ring
        _ < N * 2 ^ N := Nat.mul_lt_mul_of_pos_left h10N (by omega)
    exact lt_of_le_of_lt h1 h2
  let P_h := (Finset.Ioc (u + 1) (2 * (u + 1))).filter Nat.Prime
  have hPh_sub : P_h.image (fun p => p ^ 2) ⊆ D_set := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
    have ⟨hpIoc, hp_pr⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_Ioc] at hpIoc
    exact hQ_sub_D (prime_sq_mem_sqQ (by omega) hp_pr (by omega) (by omega))
  have hsum1 : ∑ p ∈ P_h, ((centRem h (p ^ 2) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 ≤
      ∑ d ∈ D_set, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
    rw [← Finset.sum_image (f := fun d => ((centRem h d : ℝ) / (d : ℝ)) ^ 2) (fun a _ b _ h => by nlinarith)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hPh_sub (fun _ _ _ => by positivity)
  have hterm : ∀ p ∈ P_h, (1 / 1024 : ℝ) ≤ ((centRem h (p ^ 2) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 := by
    intro p hp
    have ⟨hpIoc, hp_pr⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_Ioc] at hpIoc
    have h2h_lt : 2 * |h| < ((p ^ 2 : ℕ) : ℤ) := by
      have h1 : 2 * h.natAbs < (u + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (2 * h.natAbs)
      have h2 : (u + 1) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hpIoc.1 (by omega)
      rw [habs_eq]; exact_mod_cast lt_trans h1 h2
    rw [centRem_eq_self_of_abs_le (pow_pos hp_pr.pos 2) h2h_lt]
    have hp2_le : p ^ 2 ≤ 32 * h.natAbs := by
      have hu2 : u ^ 2 ≤ 2 * h.natAbs := by simpa [sq] using Nat.sqrt_le (2 * h.natAbs)
      have hp_le : p ≤ 4 * u := by omega
      calc p ^ 2 ≤ (4 * u) ^ 2 := Nat.pow_le_pow_left hp_le 2
        _ = 16 * u ^ 2 := by ring
        _ ≤ 16 * (2 * h.natAbs) := Nat.mul_le_mul_left 16 hu2
        _ = 32 * h.natAbs := by ring
    have hfrac : (1 / 32 : ℝ) ≤ |(h : ℝ)| / ((p ^ 2 : ℕ) : ℝ) := by
      have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp_pr.pos 2)
      rw [div_le_div_iff₀ (by norm_num) hp2_pos]
      have hcast : ((p ^ 2 : ℕ) : ℝ) ≤ 32 * |(h : ℝ)| := by
        have habs_r : |(h : ℝ)| = (h.natAbs : ℝ) := by
          rw [← Int.cast_abs, habs_eq, Int.cast_natCast]
        rw [habs_r]; exact_mod_cast hp2_le
      linarith
    have hsq := pow_le_pow_left₀ (by norm_num) hfrac 2
    conv_rhs at hsq => rw [div_pow, sq_abs, ← div_pow]
    norm_num at hsq ⊢; exact hsq
  have hPh_card := pi_dyadic_lower_bound (n := u + 1) (by omega)
  have hlog_u : Real.log ((u + 1 : ℕ) : ℝ) ≤ 19 * Real.log (N : ℝ) := by
    have hu1_le : u + 1 ≤ N ^ 19 := by
      have h3le : 3 * N ^ 18 ≤ N ^ 19 := by
        rw [pow_succ]; calc 3 * N ^ 18 ≤ N * N ^ 18 := Nat.mul_le_mul_right _ (by omega)
          _ = N ^ 18 * N := mul_comm _ _
      have hN18_pos : 1 ≤ N ^ 18 := one_le_pow₀ (by omega)
      linarith
    calc Real.log ((u + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 19) := Real.log_le_log (by positivity) (by exact_mod_cast hu1_le)
      _ = 19 * Real.log (N : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogu_pos : 0 < Real.log ((u + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u + 1))
  have hr2_le : (Nat.sqrt N : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / (10 * Real.log ((u + 1 : ℕ) : ℝ)) * (1 / 1024) := by
    have hstep1 : (N : ℝ) / (194560 * Real.log (N : ℝ)) ≤
        ((u + 1 : ℕ) : ℝ) / (10 * Real.log ((u + 1 : ℕ) : ℝ)) * (1 / 1024) := by
      have hrew : ((u + 1 : ℕ) : ℝ) / (10 * Real.log ((u + 1 : ℕ) : ℝ)) * (1 / 1024) =
          ((u + 1 : ℕ) : ℝ) / (10240 * Real.log ((u + 1 : ℕ) : ℝ)) := by ring
      rw [hrew]
      refine div_le_div₀ (by positivity) (by exact_mod_cast (by omega : N ≤ u + 1)) (by positivity) ?_
      linarith
    have hstep2 : (Nat.sqrt N : ℝ) ≤ (N : ℝ) / (194560 * Real.log (N : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      apply le_of_pow_le_pow_real (k := 4) (by omega) (Nat.cast_nonneg _)
      have hlog4 := log_pow_le_factorial_mul (x := (N : ℝ)) (by exact_mod_cast (by omega : 1 ≤ N)) 4
      have hsq2 : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
        have : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
        have h' : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        nlinarith
      have hsq4 : (Nat.sqrt N : ℝ) ^ 4 ≤ (N : ℝ) ^ 2 := by
        calc (Nat.sqrt N : ℝ) ^ 4 = ((Nat.sqrt N : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hsq2 2
      calc ((Nat.sqrt N : ℝ) * (194560 * Real.log (N : ℝ))) ^ 4
          = (194560 : ℝ) ^ 4 * (Nat.sqrt N : ℝ) ^ 4 * (Real.log (N : ℝ)) ^ 4 := by ring
        _ ≤ (194560 : ℝ) ^ 4 * (N : ℝ) ^ 2 * (((Nat.factorial 4 : ℕ) : ℝ) * (N : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq4 (by positivity)) hlog4 (by positivity) (by positivity)
        _ = (24 * (194560 : ℝ) ^ 4) * (N : ℝ) ^ 3 := by norm_num; ring
        _ = sqHypBound * (N : ℝ) ^ 3 := by rfl
        _ ≤ (N : ℝ) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hN_hyp (by positivity)
        _ = (N : ℝ) ^ 4 := by ring
    exact le_trans hstep2 hstep1
  calc (Nat.sqrt N : ℝ)
      ≤ ((u + 1 : ℕ) : ℝ) / (10 * Real.log ((u + 1 : ℕ) : ℝ)) * (1 / 1024) := hr2_le
    _ ≤ (P_h.card : ℝ) * (1 / 1024) := mul_le_mul_of_nonneg_right hPh_card (by positivity)
    _ = ∑ _p ∈ P_h, (1 / 1024 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ P_h, ((centRem h (p ^ 2) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ^ 2 := Finset.sum_le_sum hterm
    _ ≤ ∑ d ∈ D_set, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := hsum1

/-! ### Structural Lemmas for `sqB`, `sqZ`, and Peeling Tail (prevents `whnf` blowup) -/

lemma inv_le_w {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) : (1 : ℝ) / (a : ℝ) ≤ w S := by
  unfold w
  exact Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
    (fun n _ => div_nonneg zero_le_one (Nat.cast_nonneg n)) ha

lemma sqB_pos {N : ℕ} {b : ℕ} (hb : b ∈ sqB N) : 0 < b := by
  classical
  unfold sqB at hb
  rcases Finset.mem_image.mp hb with ⟨m, hm, rfl⟩
  have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  positivity

lemma sqZ_gt1_spec {N : ℕ} (hN : 4096 ≤ N) {n : ℕ} (hn : n ∈ (sqZ N).erase 1) :
    IsSquare n ∧ 1 < n := by
  classical
  have ⟨hn1, hnZ⟩ := Finset.mem_erase.mp hn
  unfold sqZ at hnZ
  rcases Finset.mem_image.mp hnZ with ⟨⟨b, S⟩, hmem, rfl⟩
  dsimp only at hn1 ⊢
  have hmem' := Finset.mem_product.mp hmem
  have hb : b ∈ sqB N := hmem'.1
  have hSsub : S ⊆ Finset.univ.biUnion (sqQ N) := Finset.mem_powerset.mp hmem'.2
  have hB_sq : IsSquare b := by
    unfold sqB at hb; rcases Finset.mem_image.mp hb with ⟨m, _, rfl⟩; exact ⟨m, by ring⟩
  have hS_sq : ∀ T : Finset ℕ, T ⊆ Finset.univ.biUnion (sqQ N) →
      IsSquare (∏ q ∈ T, q) ∧ 0 < ∏ q ∈ T, q := by
    intro T
    induction T using Finset.cons_induction with
    | empty => intro _; exact ⟨⟨1, by simp⟩, by simp⟩
    | cons q U hqU ih =>
      intro hTsub
      rw [Finset.prod_cons]
      obtain ⟨p, hp, _, _, rfl⟩ := sqQ_prime hN (hTsub (Finset.mem_cons_self q U))
      obtain ⟨⟨r, hr⟩, hpos⟩ := ih (fun x hx => hTsub (Finset.mem_cons_of_mem hx))
      exact ⟨⟨p * r, by rw [hr]; ring⟩, Nat.mul_pos (pow_pos hp.pos 2) hpos⟩
  obtain ⟨⟨r, hr⟩, hSpos⟩ := hS_sq S hSsub
  rcases hB_sq with ⟨m, rfl⟩
  have hpos : 0 < m * m * ∏ q ∈ S, q := Nat.mul_pos (sqB_pos hb) hSpos
  have hne1 : m * m * ∏ q ∈ S, q ≠ 1 := hn1
  exact ⟨⟨m * r, by rw [hr]; ring⟩, by omega⟩

lemma sq_mem_Z_gt1_of_lt {N : ℕ} (hN : 4096 ≤ N) {n : ℕ} (hsq : IsSquare n) (hgt1 : 1 < n)
    (hlt : n < N ^ 2) : n ∈ (sqZ N).erase 1 := by
  classical
  rcases hsq with ⟨k, rfl⟩
  have hkN : k < N := by nlinarith
  have hk_sm : IsSmooth N k := fun p _ hdvd => le_trans (Nat.le_of_dvd (by nlinarith) hdvd) hkN.le
  have hk_B : k * k ∈ sqB N := by
    unfold sqB
    refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, hk_sm⟩, by ring⟩
    have : N ≤ N * 2 ^ N := Nat.le_mul_of_pos_right N (pow_pos two_pos N); omega
  exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_image.mpr ⟨(k * k, ∅),
    Finset.mem_product.mpr ⟨hk_B, Finset.empty_mem_powerset _⟩, by simp⟩⟩

lemma sq_tail_bound {N : ℕ} {ε : ℝ} (hN_4096 : 4096 ≤ N) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hN_delta : 16 / ε ^ 2 ≤ (N : ℝ))
    (ds_fin : Finset ℕ) (hds_fin : ∀ d, d ∈ ds_fin ↔ 1 < d ∧ d < N ^ 2 ∧ IsSmooth N d)
    (ds : List ℕ) (hds_eq : ds = ds_fin.sort (· ≤ ·))
    (hE_erase1 : (sqE N).erase 1 = ds.toFinset.image (fun d => d ^ 2))
    (hE_erase1_sub : (sqE N).erase 1 ⊆ (sqZ N).erase 1)
    (k : ℕ) (hk : k < ds.length) :
    (1 - ε ^ 2) * (1 + ε) ^ 2 / ((ds[k] : ℝ) ^ 2) ≤
      w ((sqZ N).erase 1) - listInvSqSum (ds.take (k + 1)) := by
  classical
  set M_lim : ℕ := N * 2 ^ N - 1
  set S_all : Finset ℕ := (Finset.Icc 2 M_lim).image (fun j => j ^ 2)
  set Z_gt1 : Finset ℕ := (sqZ N).erase 1
  have hdelta : w (S_all \ Z_gt1) ≤ 8 / (N : ℝ) ^ 3 := sq_delta_le hN_4096
  have hds_nodup : ds.Nodup := hds_eq ▸ Finset.sort_nodup _ _
  have hds_mem_iff : ∀ d : ℕ, d ∈ ds ↔ 1 < d ∧ d < N ^ 2 ∧ IsSmooth N d := fun d => by
    rw [hds_eq, Finset.mem_sort, hds_fin]
  set dk := ds[k]
  have hdk_spec := (hds_mem_iff dk).mp (List.getElem_mem hk)
  set P_k : Finset ℕ := (ds.take (k + 1)).toFinset.image (fun d => d ^ 2)
  have hPk_sub : P_k ⊆ Z_gt1 := Finset.Subset.trans (hE_erase1 ▸ Finset.image_subset_image fun x hx =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))) hE_erase1_sub
  have hPk_w : w P_k = listInvSqSum (ds.take (k + 1)) :=
    (listInvSqSum_eq_w_image (ds.take (k + 1)) (hds_nodup.sublist (List.take_sublist _ _))).symm
  have hZ_diff : w (Z_gt1 \ P_k) = w Z_gt1 - w P_k := w_sdiff hPk_sub
  set Tail_k : Finset ℕ := (Finset.Ioc dk M_lim).image (fun j => j ^ 2)
  have hTail_sub : Tail_k ⊆ (Z_gt1 \ P_k) ∪ (S_all \ Z_gt1) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ioc] at hj
    by_cases hmemZ : j ^ 2 ∈ Z_gt1
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨hmemZ, ?_⟩
      intro hjPk
      rcases Finset.mem_image.mp hjPk with ⟨d, hd, hdeq⟩
      have hdj : d = j := by nlinarith
      subst hdj
      rw [List.mem_toFinset, List.mem_iff_getElem] at hd
      rcases hd with ⟨idx, hidx, hdeq'⟩
      have hidx_lt : idx < k + 1 := by have := List.length_take_le (k + 1) ds; omega
      have hds_idx : ds[idx]'(by omega) = d := by simpa [List.getElem_take] using hdeq'
      have hle_dk : d ≤ dk := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hidx_lt) with rfl | hlt
        · rw [← hds_idx]
        · have hp : ds.Pairwise (· ≤ ·) := hds_eq ▸ Finset.pairwise_sort ds_fin (· ≤ ·)
          have hrel := List.pairwise_iff_getElem.mp hp idx k (by omega) hk hlt
          rwa [hds_idx] at hrel
      omega
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
        ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj.2⟩, rfl⟩, hmemZ⟩)
  have hTail_w : w Tail_k = ∑ j ∈ Finset.Ioc dk M_lim, (1 : ℝ) / (j : ℝ) ^ 2 := by
    unfold w; rw [Finset.sum_image (fun a _ b _ h => by nlinarith)]
    refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
  have hsum_ge : w Tail_k - w (S_all \ Z_gt1) ≤ w (Z_gt1 \ P_k) := by
    have h1 := w_mono hTail_sub
    have h2 : w ((Z_gt1 \ P_k) ∪ (S_all \ Z_gt1)) ≤ w (Z_gt1 \ P_k) + w (S_all \ Z_gt1) :=
      sum_union_le_of_nonneg (fun _ _ => by positivity)
    linarith
  have hM_big : 100 * N ^ 4 ≤ M_lim + 1 := by
    have hpow_ge : ∀ n : ℕ, 20 ≤ n → 100 * n ^ 3 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ihm =>
        have hm3 : 20 * m ^ 2 ≤ m ^ 3 := by
          calc 20 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hm
            _ = m ^ 3 := by ring
        have hstep3 : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
          have hexp : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
          nlinarith
        calc 100 * (m + 1) ^ 3 ≤ 100 * (2 * m ^ 3) := Nat.mul_le_mul_left 100 hstep3
          _ = 2 * (100 * m ^ 3) := by ring
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ihm
          _ = 2 ^ (m + 1) := (_root_.pow_succ' 2 m).symm
    have h1 := hpow_ge N (by omega)
    have h2 : 100 * N ^ 4 ≤ N * 2 ^ N := by
      calc 100 * N ^ 4 = N * (100 * N ^ 3) := by ring
        _ ≤ N * 2 ^ N := Nat.mul_le_mul_left N h1
    have hpos : 1 ≤ N * 2 ^ N := Nat.mul_pos (by omega) (pow_pos two_pos N)
    omega
  have hdk_lt_M : dk < M_lim := by
    have hdk_lt : dk < N ^ 2 := hdk_spec.2.1
    have hN2_lt : N ^ 2 + 1 ≤ 100 * N ^ 4 := by
      have h1 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    omega
  have hT_ge1 := sum_inv_sq_Ioc_ge (d := dk) (M := M_lim) (by omega) hdk_lt_M
  have hM_rec : (1 : ℝ) / ((M_lim + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (100 * (N : ℝ) ^ 4) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hM_big)
  have hT_ge_half : (1 : ℝ) / (2 * (N : ℝ) ^ 2) ≤ w Tail_k := by
    rw [hTail_w]
    have h1 : (1 : ℝ) / (N : ℝ) ^ 2 ≤ (1 : ℝ) / ((dk + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by have := hdk_spec.2.1; omega : dk + 1 ≤ N ^ 2))
    have h2 : (1 : ℝ) / (100 * (N : ℝ) ^ 4) ≤ (1 : ℝ) / (2 * (N : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by norm_cast; omega); nlinarith)
    have hhalf : (1 : ℝ) / (N : ℝ) ^ 2 - (1 : ℝ) / (2 * (N : ℝ) ^ 2) = (1 : ℝ) / (2 * (N : ℝ) ^ 2) := by ring
    linarith
  have hdelta_le : w (S_all \ Z_gt1) ≤ ε ^ 2 * w Tail_k := by
    have h1 : 8 / (N : ℝ) ^ 3 ≤ ε ^ 2 * (1 / (2 * (N : ℝ) ^ 2)) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 := (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp hN_delta
      have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      have h3 : ε ^ 2 * (1 / (2 * (N : ℝ) ^ 2)) * (N : ℝ) ^ 3 = (ε ^ 2 * (N : ℝ)) / 2 := by
        field_simp [hN2_pos.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left hT_ge_half (by positivity : 0 ≤ ε ^ 2)
    linarith
  have hT_ge_sq : (1 + ε) ^ 2 / (dk : ℝ) ^ 2 ≤ w Tail_k := by
    rw [hTail_w]
    have hdk_ge2 : (2 : ℝ) ≤ (dk : ℝ) := by exact_mod_cast hdk_spec.1
    have h43 : (4 / 3 : ℝ) / (dk : ℝ) ^ 2 ≤ (1 : ℝ) / ((dk + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith
    have h100 : (1 : ℝ) / (100 * (N : ℝ) ^ 4) ≤ (1 / 100 : ℝ) / (dk : ℝ) ^ 2 := by
      have hdk2_le : (dk : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
        have h2 : dk ^ 2 ≤ (N ^ 2) ^ 2 := Nat.pow_le_pow_left hdk_spec.2.1.le 2
        rw [show (N ^ 2) ^ 2 = N ^ 4 by ring] at h2; exact_mod_cast h2
      rw [show (1 / 100 : ℝ) / (dk : ℝ) ^ 2 = 1 / (100 * (dk : ℝ) ^ 2) by ring]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h121 : (1 + ε) ^ 2 ≤ 4 / 3 - 1 / 100 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right h121 (by positivity : (0 : ℝ) ≤ (dk : ℝ) ^ 2)
    have hsub_eq : (4 / 3 - 1 / 100 : ℝ) / (dk : ℝ) ^ 2 =
        (4 / 3 : ℝ) / (dk : ℝ) ^ 2 - (1 / 100 : ℝ) / (dk : ℝ) ^ 2 := by ring
    linarith
  have h1me2 : (1 - ε ^ 2) * ((1 + ε) ^ 2 / (dk : ℝ) ^ 2) ≤ (1 - ε ^ 2) * w Tail_k :=
    mul_le_mul_of_nonneg_left hT_ge_sq (by nlinarith)
  have hrew : (1 - ε ^ 2) * ((1 + ε) ^ 2 / (dk : ℝ) ^ 2) =
      (1 - ε ^ 2) * (1 + ε) ^ 2 / (dk : ℝ) ^ 2 := by ring
  linarith

lemma sqB_dvd_fact {N : ℕ} (hN : 4096 ≤ N) {b : ℕ} (hb : b ∈ sqB N) :
    b ∣ ((N ^ 2) ^ 2).factorial := by
  classical
  rw [show (N ^ 2) ^ 2 = N ^ 4 by ring]
  have hb_sm : IsSmooth N b := by
    unfold sqB at hb; rcases Finset.mem_image.mp hb with ⟨m, hm, rfl⟩
    exact isSmooth_pow (Finset.mem_filter.mp hm).2
  have hb_le : b ≤ 2 ^ (4 * N) := by
    unfold sqB at hb
    rcases Finset.mem_image.mp hb with ⟨m, hm, rfl⟩
    have hm_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hN2N : N ≤ 2 ^ N := (Nat.lt_two_pow_self (n := N)).le
    have hm2 : m ≤ 2 ^ (2 * N) := by
      calc m ≤ N * 2 ^ N := by omega
        _ ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul_right _ hN2N
        _ = 2 ^ (2 * N) := by rw [← pow_add, two_mul]
    calc m ^ 2 ≤ (2 ^ (2 * N)) ^ 2 := Nat.pow_le_pow_left hm2 2
      _ = 2 ^ (4 * N) := by rw [← pow_mul]; congr 1; ring
  have h4N_le : 4 * N ≤ N ^ 3 := by
    calc 4 * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
      _ ≤ N * N * N := Nat.le_mul_of_pos_right _ (by omega)
      _ = N ^ 3 := by ring
  exact smooth_dvd_factorial (sqB_pos hb) hb_sm hb_le h4N_le

lemma sq_E_erase1_eq {N : ℕ} (hN : 4096 ≤ N) (ds_fin : Finset ℕ)
    (hds_fin : ∀ d, d ∈ ds_fin ↔ 1 < d ∧ d < N ^ 2 ∧ IsSmooth N d) :
    (sqE N).erase 1 = (ds_fin.sort (· ≤ ·)).toFinset.image (fun d => d ^ 2) := by
  classical
  have hto : (ds_fin.sort (· ≤ ·)).toFinset = ds_fin := by ext d; rw [List.mem_toFinset, Finset.mem_sort]
  ext n; rw [Finset.mem_erase, Finset.mem_image, hto]
  constructor
  · rintro ⟨hn1, hnE⟩
    unfold sqE at hnE
    have ⟨hnB, hnlt⟩ := Finset.mem_filter.mp hnE
    unfold sqB at hnB
    rcases Finset.mem_image.mp hnB with ⟨m, hm, rfl⟩
    have ⟨hmIcc, hmsm⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 < m := by
      have := (Finset.mem_Icc.mp hmIcc).1
      by_contra h; push Not at h; interval_cases m; simp at hn1
    exact ⟨m, (hds_fin m).mpr ⟨hm1, by nlinarith, hmsm⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    have ⟨hm1, hmlt, hmsm⟩ := (hds_fin m).mp hm
    refine ⟨by nlinarith, ?_⟩
    unfold sqE; refine Finset.mem_filter.mpr ⟨?_, by nlinarith⟩
    unfold sqB
    refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hmsm⟩, rfl⟩
    have : N * N < N * 2 ^ N := Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n := N)) (by omega)
    have : N ^ 2 = N * N := sq N
    omega

lemma sq_one_mem_B {N : ℕ} (hN : 4096 ≤ N) : 1 ∈ sqB N := by
  classical
  unfold sqB
  exact Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by
    have : 2 ≤ N * 2 ^ N := le_trans (by omega) (Nat.le_mul_of_pos_right N (pow_pos two_pos N)); omega⟩,
    isSmooth_one N⟩, by ring⟩

lemma sqB_smooth {N : ℕ} {b : ℕ} (hb : b ∈ sqB N) : IsSmooth N b := by
  classical
  unfold sqB at hb
  rcases Finset.mem_image.mp hb with ⟨m, hm, rfl⟩
  exact isSmooth_pow (Finset.mem_filter.mp hm).2

lemma sqB_coprime_sqQ {N : ℕ} (hN : 4096 ≤ N) {b : ℕ} (hb : b ∈ sqB N) (i : Fin N)
    {q : ℕ} (hq : q ∈ sqQ N i) : Nat.Coprime b q := by
  obtain ⟨p, hp, hpN, _, rfl⟩ := sqQ_prime hN (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩)
  refine Nat.Coprime.pow_right 2 ?_
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd; have := sqB_smooth hb p hp hdvd; omega

lemma sqQ_mem_bounds {N : ℕ} (hN : 4096 ≤ N) (i : Fin N) {q : ℕ} (hq : q ∈ sqQ N i) :
    (2 ^ i.1 * N) ^ 2 ≤ q ∧ q < (2 * (2 ^ i.1 * N)) ^ 2 := by
  rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  have hp_lo : 2 ^ i.1 * N < p := hp.1.1
  have hxge : 4096 ≤ 2 ^ i.1 * N := le_trans hN (Nat.le_mul_of_pos_left N (pow_pos two_pos i.1))
  have hp_lt : p < 2 * (2 ^ i.1 * N) := by
    rcases lt_or_eq_of_le hp.1.2 with hlt | heq
    · exact hlt
    · exfalso
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp (heq ▸ dvd_mul_right 2 _) |>.symm
      omega
  exact ⟨Nat.pow_le_pow_left hp_lo.le 2, Nat.pow_lt_pow_left hp_lt (by omega)⟩

lemma sqQ_card_lb {N : ℕ} (hN : 4096 ≤ N) (i : Fin N) :
    ((2 ^ i.1 * N : ℕ) : ℝ) / (10 * Real.log ((2 ^ i.1 * N : ℕ) : ℝ)) ≤ ((sqQ N i).card : ℝ) := by
  have hcard : (sqQ N i).card = ((Finset.Ioc (2 ^ i.1 * N) (2 * (2 ^ i.1 * N))).filter Nat.Prime).card :=
    Finset.card_image_of_injOn fun a _ b _ h => by nlinarith
  rw [hcard]
  exact pi_dyadic_lower_bound (le_trans hN (Nat.le_mul_of_pos_left N (pow_pos two_pos i.1)))

lemma sq_Z_gt1_dvd_lcm {N : ℕ} (hN : 4096 ≤ N) {n : ℕ} (hn : n ∈ (sqZ N).erase 1) :
    n ∣ (sqD N).lcm id := by
  classical
  by_cases hnD : n ∈ sqD N
  · exact Finset.dvd_lcm hnD
  · have ⟨hn1, hnZ⟩ := Finset.mem_erase.mp hn
    have hnE : n ∈ sqE N := by
      unfold sqD at hnD; rw [Finset.mem_sdiff] at hnD; push Not at hnD; exact hnD hnZ
    have hnB : n ∈ sqB N := by unfold sqE at hnE; exact (Finset.mem_filter.mp hnE).1
    have hQ0_ne : (sqQ N ⟨0, by omega⟩).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := sqQ_card_lb hN ⟨0, by omega⟩
      have hlog : 0 < Real.log (((2 ^ 0 * N : ℕ) : ℝ)) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < 2 ^ 0 * N))
      have hpos_r : (0 : ℝ) < ((sqQ N ⟨0, by omega⟩).card : ℝ) :=
        lt_of_lt_of_le (by positivity) h1
      exact_mod_cast hpos_r
    obtain ⟨q0, hq0⟩ := hQ0_ne
    have hnq_memZ : n * q0 ∈ sqZ N := Finset.mem_image.mpr ⟨(n, {q0}),
      Finset.mem_product.mpr ⟨hnB, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
        (Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hq0⟩))⟩, by simp⟩
    have hnq_notE : n * q0 ∉ sqE N := by
      intro hE
      unfold sqE at hE
      have hcop := sqB_coprime_sqQ hN (Finset.mem_filter.mp hE).1 ⟨0, by omega⟩ hq0
      have hdvd1 : q0 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_left q0 n) dvd_rfl
      have hq0_eq1 : q0 = 1 := Nat.dvd_one.mp hdvd1
      have hq0_ge := (sqQ_mem_bounds hN ⟨0, by omega⟩ hq0).1
      nlinarith
    exact dvd_trans (dvd_mul_right n q0) (Finset.dvd_lcm (Finset.mem_sdiff.mpr ⟨hnq_memZ, hnq_notE⟩))

/-- Builds `CircleMethodData` for `sqD N` and invokes `exists_x0_circleMethod` output `h_cm`. -/
lemma sq_solCount_ge_two {N : ℕ} {ε_lo α_hi α : ℝ} {r_target : ℤ}
    (hN_4096 : 4096 ≤ N) (hN_hyp : sqHypBound ≤ (N : ℝ))
    (hα_ge : 1 + ε_lo ≤ α) (hα_le : α ≤ α_hi) (hα_gt : 1 < α)
    (hm_pos : 0 < (sqD N).lcm id)
    (hw_eq : w (sqD N) = α * ((r_target : ℝ) / (((sqD N).lcm id : ℕ) : ℝ)))
    (h_cm : ∀ (C : CircleMethodData), C.e = 2 → N ≤ C.x0 →
      (∀ (i : Fin C.s) (hi : i.1 + 1 < C.s), C.x ⟨i.1 + 1, hi⟩ = 2 * C.x i) →
      (∀ b ∈ C.B, b ∣ (C.y0 ^ 2).factorial) →
      1 + ε_lo ≤ C.α → C.α ≤ α_hi →
      (∀ h : ℤ, (C.y0 : ℤ) ≤ 2 * |h| → |h| ≤ (C.y0 : ℤ) ^ (C.t - 2) →
        (C.r2 : ℝ) ≤ ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2) →
      2 ≤ solCount C.D C.m C.r_target) :
    2 ≤ solCount (sqD N) ((sqD N).lcm id) r_target := by
  classical
  let x_fn : Fin N → ℕ := fun i => 2 ^ i.1 * N
  have hQ_card_ub : ∀ i : Fin N, (sqQ N i).card ≤ x_fn i := by
    intro i
    have hcard : (sqQ N i).card = ((Finset.Ioc (x_fn i) (2 * x_fn i)).filter Nat.Prime).card :=
      Finset.card_image_of_injOn fun a _ b _ h => by nlinarith
    rw [hcard]
    calc ((Finset.Ioc (x_fn i) (2 * x_fn i)).filter Nat.Prime).card
        ≤ (Finset.Ioc (x_fn i) (2 * x_fn i)).card := Finset.card_filter_le _ _
      _ = x_fn i := by rw [Nat.card_Ioc]; omega
  have hQ_coprime : ∀ i j, ∀ q1 ∈ sqQ N i, ∀ q2 ∈ sqQ N j, q1 ≠ q2 → Nat.Coprime q1 q2 := by
    intro i j q1 hq1 q2 hq2 hne
    obtain ⟨p1, hp1, _, _, rfl⟩ := sqQ_prime hN_4096 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq1⟩)
    obtain ⟨p2, hp2, _, _, rfl⟩ := sqQ_prime hN_4096 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hq2⟩)
    have hpne : p1 ≠ p2 := fun h => hne (by rw [h])
    exact ((Nat.coprime_primes hp1 hp2).mpr hpne).pow 2 2
  have hB_le_z : ∀ b ∈ sqB N, b ≤ 4 * (x_fn ⟨N - 1, by omega⟩) ^ 2 := by
    intro b hb; unfold sqB at hb
    rcases Finset.mem_image.mp hb with ⟨m, hm, rfl⟩
    have hm_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have h2pow : 2 * 2 ^ (N - 1) = 2 ^ N := by rw [← _root_.pow_succ', show N - 1 + 1 = N by omega]
    have h4eq : 4 * (x_fn ⟨N - 1, by omega⟩) ^ 2 = (N * 2 ^ N) ^ 2 := by
      dsimp only [x_fn]
      calc 4 * (2 ^ (N - 1) * N) ^ 2 = (N * (2 * 2 ^ (N - 1))) ^ 2 := by ring
        _ = (N * 2 ^ N) ^ 2 := by rw [h2pow]
    rw [h4eq]; exact Nat.pow_le_pow_left (by omega) 2
  let C : CircleMethodData := {
    e := 2, he := le_rfl, s := N, hs := by omega, x := x_fn
    hx_step := fun i hi => by dsimp only [x_fn]; rw [_root_.pow_succ']; ring_nf; exact le_rfl
    Q := sqQ N
    hQ_mem := fun i q hq => sqQ_mem_bounds hN_4096 i hq
    hQ_card_lb := fun i => sqQ_card_lb hN_4096 i
    hQ_card_ub := hQ_card_ub
    hQ_coprime := hQ_coprime
    B := sqB N, E := sqE N, D := sqD N
    h1_mem_B := sq_one_mem_B hN_4096
    hB_pos := fun _ hb => sqB_pos hb
    hB_coprime := fun _ hb i _ hq => sqB_coprime_sqQ hN_4096 hb i hq
    hE_sub_B := fun _ hx => (Finset.mem_filter.mp (by unfold sqE at hx; exact hx)).1
    hE_small := fun b hb hlt => by unfold sqE; exact Finset.mem_filter.mpr ⟨hb, by dsimp only [x_fn] at hlt; simp at hlt; nlinarith⟩
    hB_le_z := hB_le_z
    hD_eq := fun d => by
      simp only [sqD, sqZ, Finset.mem_sdiff, Finset.mem_image, Finset.mem_product,
        Finset.mem_powerset, Prod.exists]
      exact ⟨fun ⟨⟨b, S, ⟨hb, hS⟩, heq⟩, hnE⟩ => ⟨hnE, b, hb, S, hS, heq.symm⟩,
        fun ⟨hnE, b, hb, S, hS, heq⟩ => ⟨⟨b, S, ⟨hb, hS⟩, heq.symm⟩, hnE⟩⟩
    m := (sqD N).lcm id, hm_pos := hm_pos
    hm_eq_lcm := fun n => ⟨fun h => Finset.lcm_dvd h, fun h x hx => dvd_trans (Finset.dvd_lcm hx) h⟩
    r_target := r_target, α := α, hα := hα_gt
    hw_eq := hw_eq
  }
  have hQ_sub_D : Finset.univ.biUnion (sqQ N) ⊆ sqD N := by
    intro q hq
    have h1 := C.mul_prod_mem_D (by simp [C, CircleMethodData.x0, CircleMethodData.i0, x_fn]; omega)
      (sq_one_mem_B hN_4096) (S := {q}) (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_nonempty q)
    simpa [C] using h1
  exact h_cm C rfl (by simp [C, CircleMethodData.x0, CircleMethodData.i0, x_fn])
    (fun i hi => by dsimp only [C, x_fn]; rw [_root_.pow_succ']; ring)
    (fun b hb => by
      have : C.y0 = N ^ 2 := by simp [C, CircleMethodData.y0, CircleMethodData.y, CircleMethodData.i0, x_fn]
      rw [this]; exact sqB_dvd_fact hN_4096 hb)
    hα_ge hα_le (fun h hlo hhi => by
      have hCx0 : C.x0 = N := by simp [C, CircleMethodData.x0, CircleMethodData.i0, x_fn]
      have hCy0 : C.y0 = N ^ 2 := by simp [C, CircleMethodData.y0, CircleMethodData.y, CircleMethodData.i0, x_fn]
      have hCr2 : C.r2 = Nat.sqrt N := by unfold CircleMethodData.r2; rw [hCx0]
      rw [hCy0] at hlo hhi; rw [hCr2]
      exact sq_hyp3 hN_4096 hN_hyp (sqD N) hQ_sub_D hlo hhi)

lemma sq_one_mem_E {N : ℕ} (hN : 4096 ≤ N) : 1 ∈ sqE N := by
  unfold sqE
  have h1_lt : 1 < N ^ 4 := lt_of_lt_of_le (by omega : 1 < N) (Nat.le_self_pow (by omega) N)
  exact Finset.mem_filter.mpr ⟨sq_one_mem_B hN, h1_lt⟩

lemma sq_E_erase1_sub_Z_gt1 {N : ℕ} : (sqE N).erase 1 ⊆ (sqZ N).erase 1 := by
  intro n hn
  have ⟨hn1, hnE⟩ := Finset.mem_erase.mp hn
  unfold sqE at hnE
  exact Finset.mem_erase.mpr ⟨hn1, Finset.mem_image.mpr ⟨(n, ∅),
    Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hnE).1, Finset.empty_mem_powerset _⟩, by simp⟩⟩

lemma sq_D_eq_diff {N : ℕ} (hN : 4096 ≤ N) : sqD N = (sqZ N).erase 1 \ (sqE N).erase 1 := by
  have h1E := sq_one_mem_E hN
  ext n; simp only [sqD, Finset.mem_sdiff, Finset.mem_erase]
  exact ⟨fun ⟨hnZ, hnE⟩ => ⟨⟨fun h => hnE (h ▸ h1E), hnZ⟩, fun ⟨_, h⟩ => hnE h⟩,
    fun ⟨⟨hn1, hnZ⟩, hnE⟩ => ⟨hnZ, fun h => hnE ⟨hn1, h⟩⟩⟩

attribute [irreducible] sqQ sqB sqZ sqE sqD

/-! ### Main Theorem: Erdős Problem #318 Part (ii) (Larsen 2026, Theorem 6) -/

/-- **Erdős Problem #318 Part (ii) (Daniel Larsen 2026, Theorem 6):**
The set of perfect squares greater than `1` has property `P₁`. -/
theorem erdos_318_parts_ii : P₁ ({n : ℕ | IsSquare n} \ {1}) := by
  apply P₁_of_partition
  intro X0 Y0 hX0ne hY0ne hunion0 hdisj0
  let _ : DecidablePred (· ∈ Y0) := Classical.decPred _
  have hA_eq : ({n : ℕ | IsSquare n} \ {1}) \ {0} = {n : ℕ | IsSquare n ∧ 1 < n} := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hsq, hn1⟩, hn0⟩; exact ⟨hsq, by omega⟩
    · rintro ⟨hsq, hgt1⟩; exact ⟨⟨hsq, by omega⟩, by omega⟩
  rw [hA_eq] at hunion0
  obtain ⟨x_min, hx_min⟩ := hX0ne
  obtain ⟨y_min, hy_min⟩ := hY0ne
  have hx_sq : IsSquare x_min ∧ 1 < x_min := by
    have : x_min ∈ {n : ℕ | IsSquare n ∧ 1 < n} := hunion0 ▸ Or.inl hx_min; exact this
  have hy_sq : IsSquare y_min ∧ 1 < y_min := by
    have : y_min ∈ {n : ℕ | IsSquare n ∧ 1 < n} := hunion0 ▸ Or.inr hy_min; exact this
  set ε : ℝ := min (1 / 10) (1 / (10 * (x_min : ℝ)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by have := hx_sq.2; positivity)
  have hε_le10 : ε ≤ 1 / 10 := min_le_left _ _
  have hε_le_xmin : ε ≤ 1 / (10 * (x_min : ℝ)) := min_le_right _ _
  set α_hi : ℝ := max (y_min : ℝ) (2 / ε)
  have hα_hi_ge : 1 + ε / 8 ≤ α_hi := by
    have h20 : 20 ≤ 2 / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
    exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨X_cm, hX_cm4096, h_cm⟩ := exists_x0_circleMethod 2 le_rfl (ε / 8) α_hi (by linarith) hα_hi_ge
  obtain ⟨N, hN_cm, hN_hyp, hN_delta, hN_x, hN_y⟩ : ∃ N : ℕ,
      X_cm ≤ N ∧ sqHypBound ≤ (N : ℝ) ∧ 16 / ε ^ 2 ≤ (N : ℝ) ∧
      x_min + 10 ≤ N ∧ y_min + 10 ≤ N := by
    let c1 : ℕ := Nat.ceil sqHypBound
    let c2 : ℕ := Nat.ceil (16 / ε ^ 2)
    let N0 : ℕ := max (max X_cm c1) (max c2 (max x_min y_min + 10))
    have hc1_le : c1 ≤ N0 := le_trans (le_max_right _ _) (le_max_left _ _)
    have hc2_le : c2 ≤ N0 := le_trans (le_max_left _ _) (le_max_right _ _)
    have hxy_le : max x_min y_min + 10 ≤ N0 := le_trans (le_max_right _ _) (le_max_right _ _)
    have hc1_r : sqHypBound ≤ (c1 : ℝ) := Nat.le_ceil _
    have hc2_r : 16 / ε ^ 2 ≤ (c2 : ℝ) := Nat.le_ceil _
    refine ⟨N0, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans hc1_r (Nat.cast_le.mpr hc1_le),
      le_trans hc2_r (Nat.cast_le.mpr hc2_le),
      ?_, ?_⟩
    · have h2 : x_min ≤ max x_min y_min := le_max_left _ _; omega
    · have h2 : y_min ≤ max x_min y_min := le_max_right _ _; omega
  have hN_4096 : 4096 ≤ N := le_trans hX_cm4096 hN_cm
  set Z_gt1 : Finset ℕ := (sqZ N).erase 1
  have hZ_gt1_gt1 : ∀ n ∈ Z_gt1, IsSquare n ∧ 1 < n := fun n hn => sqZ_gt1_spec hN_4096 hn
  have hZ_gt1_sub : (↑Z_gt1 : Set ℕ) ⊆ {n : ℕ | IsSquare n ∧ 1 < n} := fun n hn => hZ_gt1_gt1 n hn
  have hwZ_lt1 : w Z_gt1 < 1 := w_lt_one_of_squares_gt_one hZ_gt1_gt1
  have hN_le_sq : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
  have hx_memZ : x_min ∈ Z_gt1 := sq_mem_Z_gt1_of_lt hN_4096 hx_sq.1 hx_sq.2 (by omega)
  have hy_memZ : y_min ∈ Z_gt1 := sq_mem_Z_gt1_of_lt hN_4096 hy_sq.1 hy_sq.2 (by omega)
  set Y_fin : Finset ℕ := Z_gt1.filter (· ∈ Y0)
  have hy_mem_Yfin : y_min ∈ Y_fin := Finset.mem_filter.mpr ⟨hy_memZ, hy_min⟩
  have hx_not_Yfin : x_min ∉ Y_fin := fun h => Set.disjoint_left.mp hdisj0 hx_min (Finset.mem_filter.mp h).2
  have hb0_pos : 0 < w Y_fin := by
    have h1 : (1 : ℝ) / (y_min : ℝ) ≤ w Y_fin := inv_le_w hy_mem_Yfin
    have h2 : (0 : ℝ) < (1 : ℝ) / (y_min : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
    linarith
  have ha0_ge : w Y_fin + 1 / (x_min : ℝ) ≤ w Z_gt1 := by
    have hsub : insert x_min Y_fin ⊆ Z_gt1 := Finset.insert_subset hx_memZ (Finset.filter_subset _ _)
    have h1 := w_mono hsub
    have h2 : w (insert x_min Y_fin) = 1 / (x_min : ℝ) + w Y_fin := by
      unfold w; exact Finset.sum_insert hx_not_Yfin
    linarith
  have hab0 : (1 + ε / 8) * w Y_fin < w Z_gt1 := by
    have hx_pos : (0 : ℝ) < (x_min : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_pos : (0 : ℝ) < 1 / (x_min : ℝ) := one_div_pos.mpr hx_pos
    have hwY_lt1 : w Y_fin < 1 := by linarith
    have hεx : ε / 8 < 1 / (x_min : ℝ) := by
      have : 1 / (10 * (x_min : ℝ)) < 1 / (x_min : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hx_pos]; linarith
      linarith
    have hprod : (ε / 8) * w Y_fin < 1 / (x_min : ℝ) := by
      calc (ε / 8) * w Y_fin < (ε / 8) * 1 := mul_lt_mul_of_pos_left hwY_lt1 (by linarith)
        _ = ε / 8 := mul_one _
        _ < 1 / (x_min : ℝ) := hεx
    linarith
  have ha0_div_b0_le : w Z_gt1 / w Y_fin ≤ (y_min : ℝ) := by
    rw [div_le_iff₀ hb0_pos]
    have h1 : (1 : ℝ) / (y_min : ℝ) ≤ w Y_fin := inv_le_w hy_mem_Yfin
    have hy_pos : (0 : ℝ) < (y_min : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 := mul_le_mul_of_nonneg_left h1 hy_pos.le
    rw [mul_one_div_cancel hy_pos.ne'] at h2; linarith
  -- Peeling list `ds` of `N`-smooth numbers in `(1, N^2)`
  let _ : DecidablePred (IsSmooth N) := Classical.decPred _
  set ds_fin : Finset ℕ := (Finset.Ioo 1 (N ^ 2)).filter (IsSmooth N)
  set ds : List ℕ := ds_fin.sort (· ≤ ·)
  have hds_nodup : ds.Nodup := Finset.sort_nodup _ _
  have hds_mem_iff : ∀ d : ℕ, d ∈ ds ↔ 1 < d ∧ d < N ^ 2 ∧ IsSmooth N d := fun d => by
    rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_Ioo]; tauto
  have hE_erase1 : (sqE N).erase 1 = ds.toFinset.image (fun d => d ^ 2) :=
    sq_E_erase1_eq hN_4096 ds_fin (fun d => by simp only [ds_fin, Finset.mem_filter, Finset.mem_Ioo]; tauto)
  have hE_erase1_sub : (sqE N).erase 1 ⊆ Z_gt1 := sq_E_erase1_sub_Z_gt1
  have htail : ∀ k : ℕ, (hk : k < ds.length) →
      (1 - ε ^ 2) * (1 + ε) ^ 2 / ((ds[k] : ℝ) ^ 2) ≤
        w Z_gt1 - listInvSqSum (ds.take (k + 1)) := fun k hk =>
    sq_tail_bound hN_4096 hε_pos hε_le10 hN_delta ds_fin
      (fun d => by simp only [ds_fin, Finset.mem_filter, Finset.mem_Ioo]; tauto)
      ds rfl hE_erase1 hE_erase1_sub k hk
  -- Run `peeling_recursion` and fire `sq_solCount_ge_two`!
  obtain ⟨a_end, b_end, S_peel, hS_sub, ha_end, hb_end, hb_pos, hab_end, hratio_end⟩ :=
    peeling_recursion ε hε_pos hε_le10 ds (fun d hd => (hds_mem_iff d).mp hd |>.1) hds_nodup
      (w Z_gt1) (w Y_fin) hb0_pos hab0 htail
  have hD_eq_diff : sqD N = Z_gt1 \ (sqE N).erase 1 := sq_D_eq_diff hN_4096
  have hwD_eq : w (sqD N) = a_end := by
    rw [ha_end, hD_eq_diff, w_sdiff hE_erase1_sub, hE_erase1, ← listInvSqSum_eq_w_image ds hds_nodup]
  set m : ℕ := (sqD N).lcm id
  have hD_pos : ∀ d ∈ sqD N, 0 < d := fun d hd =>
    lt_trans Nat.zero_lt_one (hZ_gt1_gt1 d (Finset.mem_sdiff.mp (hD_eq_diff ▸ hd)).1).2
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [Finset.lcm_eq_zero_iff] at h0; rcases h0 with ⟨d, hd, hd0⟩; exact (hD_pos d hd).ne' hd0
  have hS_sub_Z : S_peel ⊆ Z_gt1 := Finset.Subset.trans hS_sub (hE_erase1 ▸ hE_erase1_sub)
  set r_target : ℤ := (∑ y ∈ Y_fin, ((m / y : ℕ) : ℤ)) - (∑ s ∈ S_peel, ((m / s : ℕ) : ℤ))
  have hr_eq : (r_target : ℝ) / (m : ℝ) = b_end := by
    rw [hb_end]; dsimp only [r_target]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hsum_w : ∀ F : Finset ℕ, F ⊆ Z_gt1 → (∑ x ∈ F, ((m / x : ℕ) : ℝ)) / (m : ℝ) = w F := by
      intro F hF; unfold w; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (hZ_gt1_gt1 x (hF hx)).2)
      have hdvd : x ∣ m := sq_Z_gt1_dvd_lcm hN_4096 (hF hx)
      rw [Nat.cast_div hdvd hx_pos.ne']; field_simp [hm_ne, hx_pos.ne']
    rw [Int.cast_sub, Int.cast_sum, Int.cast_sum, sub_div]
    simp only [Int.cast_natCast]
    rw [hsum_w Y_fin (Finset.filter_subset _ _), hsum_w S_peel hS_sub_Z]
  set α : ℝ := a_end / b_end
  have hα_ge : 1 + ε / 8 ≤ α := (le_div_iff₀ hb_pos).mpr hab_end.le
  have hα_le : α ≤ α_hi := (div_le_iff₀ hb_pos).mpr
    (le_trans hratio_end (mul_le_mul_of_nonneg_right (max_le_max ha0_div_b0_le le_rfl) hb_pos.le))
  have hsol : 2 ≤ solCount (sqD N) m r_target :=
    sq_solCount_ge_two hN_4096 hN_hyp hα_ge hα_le (by linarith) hm_pos
      (by rw [hwD_eq, hr_eq]; dsimp only [α]; field_simp [hb_pos.ne'])
      (fun C he hN0 => h_cm C he (le_trans hN_cm hN0))
  have hwD_lt1 : w (sqD N) < 1 := lt_of_le_of_lt (w_mono (hD_eq_diff ▸ Finset.sdiff_subset)) hwZ_lt1
  have hr_pos : 0 < r_target := by
    have : 0 < (r_target : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hm_pos)).mp (hr_eq ▸ hb_pos)
    exact_mod_cast this
  have hr_lt : r_target < (m : ℤ) := by
    have h1 : (r_target : ℝ) / (m : ℝ) < 1 := by
      have hpos_eb : 0 < (ε / 8) * b_end := mul_pos (by linarith) hb_pos
      rw [hr_eq]; linarith [hab_end, hwD_eq, hwD_lt1]
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hm_pos)).mp h1
  obtain ⟨D1, D2, hD1_sub, hD2_sub, hD12_ne, hD1_w, hD2_w⟩ :=
    CircleMethodData.exists_two_subsets_of_solCount (sqD N) m r_target hm_pos hD_pos
      (fun d hd => Finset.dvd_lcm hd) hwD_lt1 hr_pos hr_lt hsol
  have hexD' : ∃ D' : Finset ℕ, D' ⊆ sqD N ∧ D' ≠ Y_fin \ S_peel ∧ w D' = b_end := by
    by_cases h1 : D1 ≠ Y_fin \ S_peel
    · exact ⟨D1, hD1_sub, h1, hr_eq ▸ hD1_w⟩
    · push Not at h1
      exact ⟨D2, hD2_sub, fun h2 => hD12_ne (h1.trans h2.symm), hr_eq ▸ hD2_w⟩
  obtain ⟨D', hD'_sub, hD'_ne, hD'_w⟩ := hexD'
  set Z' : Finset ℕ := S_peel ∪ D'
  have hdisj_SD' : Disjoint S_peel D' := by
    rw [Finset.disjoint_left]; intro x hxS hxD'
    have hxD'' := Finset.mem_sdiff.mp (hD_eq_diff ▸ hD'_sub hxD')
    exact hxD''.2 (hE_erase1.symm ▸ hS_sub hxS)
  have hwZ' : w Z' = w Y_fin := by rw [w_union_disjoint hdisj_SD', hD'_w, hb_end]; ring
  have hZ'_sub_Z : Z' ⊆ Z_gt1 := Finset.union_subset hS_sub_Z
    (Finset.Subset.trans hD'_sub (hD_eq_diff ▸ Finset.sdiff_subset))
  have hZ'_not_sub : ¬ Z' ⊆ Y_fin := by
    intro hsub
    by_cases heq : Z' = Y_fin
    · apply hD'_ne; rw [← heq]; ext x
      simp only [Z', Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun hx => ⟨Or.inr hx, fun hxS => Finset.disjoint_left.mp hdisj_SD' hxS hx⟩,
        fun ⟨hx, hnotS⟩ => hx.elim (fun h => absurd h hnotS) id⟩
    · obtain ⟨y, hyY, hyZ'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
      have hy_pos : 0 < y := lt_trans Nat.zero_lt_one (hZ_gt1_gt1 y (Finset.mem_filter.mp hyY).1).2
      have hle := w_mono (Finset.insert_subset hyY hsub)
      have hins : w (insert y Z') = 1 / (y : ℝ) + w Z' := by unfold w; exact Finset.sum_insert hyZ'
      have hpos : (0 : ℝ) < 1 / (y : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hy_pos)
      linarith
  set F := Z' \ Y_fin
  set G := Y_fin \ Z'
  have hF_ne : F.Nonempty := Finset.sdiff_nonempty.mpr hZ'_not_sub
  have hF_sub : (↑F : Set ℕ) ⊆ X0 := by
    intro n hn
    have ⟨hnZ', hnNotY⟩ := Finset.mem_sdiff.mp hn
    rcases (hunion0.symm ▸ hZ_gt1_sub (hZ'_sub_Z hnZ') : n ∈ X0 ∪ Y0) with h | h
    · exact h
    · exact absurd (Finset.mem_filter.mpr ⟨hZ'_sub_Z hnZ', h⟩) hnNotY
  have hG_sub : (↑G : Set ℕ) ⊆ Y0 := fun n hn => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2
  have hwFG : w F = w G := by
    have h1 : w F + w (Z' ∩ Y_fin) = w Z' := by
      rw [← w_union_disjoint (Finset.disjoint_sdiff_inter Z' Y_fin), Finset.sdiff_union_inter]
    have h2 : w G + w (Y_fin ∩ Z') = w Y_fin := by
      rw [← w_union_disjoint (Finset.disjoint_sdiff_inter Y_fin Z'), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at h2; linarith
  have hG_ne : G.Nonempty := by
    by_contra hGe; rw [Finset.not_nonempty_iff_eq_empty.mp hGe] at hwFG
    obtain ⟨x, hxF⟩ := hF_ne
    have hx_pos : 0 < x := lt_trans Nat.zero_lt_one (hZ_gt1_gt1 x (hZ'_sub_Z (Finset.mem_sdiff.mp hxF).1)).2
    have hpos : (0 : ℝ) < w F := lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hx_pos))
      (inv_le_w hxF)
    have hw0 : w ∅ = 0 := by unfold w; simp
    linarith
  exact ⟨F, G, hF_ne, hG_ne, hF_sub, hG_sub, hwFG⟩

end JSP000264
