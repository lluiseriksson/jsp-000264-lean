import JSP000264.CircleKernel

open Filter Set Finset Nat Real Complex
open scoped Real Nat

namespace JSP000264

/-! ### Elementary analytic and combinatorial helpers for Larsen's Circle Method -/

/-- Telescoping bound: `∑_{n ∈ S} 1/n^3 ≤ 4 / M^2` for any finite `S` of naturals `≥ M ≥ 2`. -/
lemma sum_inv_cube_le_four_div_sq (S : Finset ℕ) {M : ℕ} (hM : 2 ≤ M)
    (hS : ∀ n ∈ S, M ≤ n) :
    ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ 3 ≤ 4 / (M : ℝ) ^ 2 := by
  by_cases hSne : S.Nonempty
  · let K := S.sup id
    have hsub : S ⊆ Finset.Icc M K := by
      intro n hn
      rw [Finset.mem_Icc]
      exact ⟨hS n hn, Finset.le_sup (f := id) hn⟩
    have hle1 : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ 3 ≤
        ∑ n ∈ Finset.Icc M K, (1 : ℝ) / (n : ℝ) ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    -- `1 / n^3 ≤ 1 / (n - 1)^2 - 1 / n^2` for `n ≥ 2`
    have hterm : ∀ n ∈ Finset.Icc M K,
        (1 : ℝ) / (n : ℝ) ^ 3 ≤
          (1 : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / (n : ℝ) ^ 2 := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn2 : 2 ≤ n := le_trans hM hn.1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have : 1 ≤ n - 1 := by omega
        positivity
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have hn1_r : (0 : ℝ) < (n : ℝ) - 1 := by rw [← hcast]; exact hn1_pos
      rw [hcast, div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have h1 : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
      have h2 : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) h1 2
      have h3 : (n : ℝ) ^ 2 ≤ (n : ℝ) * (2 * (n : ℝ) - 1) := by nlinarith
      calc (1 : ℝ) * (((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2)
          = ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * (2 * (n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (1 * (n : ℝ) ^ 2 - ((n : ℝ) - 1) ^ 2 * 1) * (n : ℝ) ^ 3 := by ring
    have hMK : M ≤ K := by
      obtain ⟨n0, hn0⟩ := hSne
      exact le_trans (hS n0 hn0) (Finset.le_sup (f := id) hn0)
    have htele : ∀ K' : ℕ, M ≤ K' →
        ∑ n ∈ Finset.Icc M K',
          ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / (n : ℝ) ^ 2) =
        (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / (K' : ℝ) ^ 2 := by
      intro K' hMK'
      induction K', hMK' using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [show Finset.Icc M (k + 1) = insert (k + 1) (Finset.Icc M k) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        simp only [Nat.add_sub_cancel]
        ring
    have hM1 : (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ^ 2 ≤ 4 / (M : ℝ) ^ 2 := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
        have : 1 ≤ M - 1 := by omega
        positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnat : M ≤ 2 * (M - 1) := by omega
      have hreal : (M : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hsq : (M : ℝ) ^ 2 ≤ (2 * ((M - 1 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hM_pos.le hreal 2
      linarith
    have hK_nn : (0 : ℝ) ≤ (1 : ℝ) / (K : ℝ) ^ 2 := by positivity
    calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ 3
        ≤ ∑ n ∈ Finset.Icc M K, (1 : ℝ) / (n : ℝ) ^ 3 := hle1
      _ ≤ ∑ n ∈ Finset.Icc M K, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / (K : ℝ) ^ 2 := htele K hMK
      _ ≤ (1 : ℝ) / ((M - 1 : ℕ) : ℝ) ^ 2 := by linarith
      _ ≤ 4 / (M : ℝ) ^ 2 := hM1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    positivity

/-- For any finite set `S` of positive naturals, `∑_{n ∈ S} 1/n^3 ≤ 2`. -/
lemma sum_inv_cube_le_two (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) :
    ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ 3 ≤ 2 := by
  have h1 := sum_inv_cube_le_four_div_sq (S.erase 1) (M := 2) le_rfl (fun n hn => by
    have hmem := Finset.mem_erase.mp hn
    have hpos := hS n hmem.2
    omega)
  have h4 : (4 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
  rw [h4] at h1
  by_cases h1mem : 1 ∈ S
  · rw [← Finset.add_sum_erase _ _ h1mem]
    simp only [Nat.cast_one, one_pow, div_one]; linarith
  · rw [Finset.erase_eq_of_notMem h1mem] at h1
    linarith

lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have h2 : 1 ≤ ∏ i ∈ t, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_of_nonneg (s := t a) (t := u.biUnion t) (f := f) (fun x hx => by
      rw [← Finset.biUnion_insert] at hx; exact hf x hx)
    have h2 := ih fun x hx => hf x (by rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ hx)
    linarith

lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi => by linarith [hf i hi])
    (fun i _ => by linarith [Real.add_one_le_exp (f i)])

lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [Real.exp_neg] at h1
  have hpos : 0 < 1 - u := by linarith
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hle : Real.exp u ≤ 1 / (1 - u) := by
    rw [le_div_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
    linarith
  have h2 : 1 / (1 - u) - 1 ≤ 2 * u := by
    have hsub : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [hpos.ne']; ring
    rw [hsub, div_le_iff₀ hpos]
    have : 2 * u * (1 - u) - u = u * (1 - 2 * u) := by ring
    have : 0 ≤ u * (1 - 2 * u) := mul_nonneg hu0 (by linarith)
    linarith
  linarith

/-- Pairwise coprime elements `> 1` have injective subset products. -/
lemma prod_coprime_inj {Q : Finset ℕ} (hgt1 : ∀ q ∈ Q, 1 < q)
    (hcop : ∀ q1 ∈ Q, ∀ q2 ∈ Q, q1 ≠ q2 → Nat.Coprime q1 q2) :
    Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) (Q.powerset : Set (Finset ℕ)) := by
  intro S1 hS1 S2 hS2 heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS1 hS2
  have hsub : ∀ A B : Finset ℕ, A ⊆ Q → B ⊆ Q →
      (∏ q ∈ A, q) = (∏ q ∈ B, q) → A ⊆ B := by
    intro A B hA hB hprod q hq
    by_contra hqB
    have hdvd : q ∣ ∏ r ∈ B, r := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ hq
    have hcop_prod : Nat.Coprime q (∏ r ∈ B, r) :=
      Nat.Coprime.prod_right fun r hr => hcop q (hA hq) r (hB hr) (fun h => hqB (h ▸ hr))
    have hdvd1 : q ∣ 1 := hcop_prod.dvd_of_dvd_mul_left (by simpa using hdvd)
    have hq1 : q = 1 := Nat.dvd_one.mp hdvd1
    have := hgt1 q (hA hq)
    omega
  exact Finset.Subset.antisymm (hsub S1 S2 hS1 hS2 heq) (hsub S2 S1 hS2 hS1 heq.symm)

lemma prod_dvd_of_nat_coprime {S : Finset ℕ} {n : ℕ}
    (hcop : ∀ q1 ∈ S, ∀ q2 ∈ S, q1 ≠ q2 → Nat.Coprime q1 q2)
    (hdvd : ∀ q ∈ S, q ∣ n) : (∏ q ∈ S, q) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : a ∣ n := hdvd a (Finset.mem_insert_self a t)
    have ht_dvd : (∏ q ∈ t, q) ∣ n :=
      ih (fun q1 h1 q2 h2 hne => hcop q1 (Finset.mem_insert_of_mem h1) q2 (Finset.mem_insert_of_mem h2) hne)
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hcop_at : Nat.Coprime a (∏ q ∈ t, q) :=
      Nat.Coprime.prod_right fun q hq =>
        hcop a (Finset.mem_insert_self a t) q (Finset.mem_insert_of_mem hq) (fun h => ha (h ▸ hq))
    exact hcop_at.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

/-- Lower bound on `|(S.powersetCard t)| = choose |S| t` when `2 * t ≤ |S|`. -/
lemma card_powersetCard_ge (S : Finset ℕ) (t : ℕ) (hS : 2 * t ≤ S.card) :
    ((S.card : ℝ) / 2) ^ t / (t.factorial : ℝ) ≤ ((S.powersetCard t).card : ℝ) := by
  rw [Finset.card_powersetCard]
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  rw [div_le_iff₀ hfac_pos]
  have hdesc : (S.card.choose t : ℝ) * (t.factorial : ℝ) = (S.card.descFactorial t : ℝ) := by
    exact_mod_cast (mul_comm (t.factorial) (S.card.choose t) ▸
      (Nat.descFactorial_eq_factorial_mul_choose S.card t).symm)
  rw [hdesc, Nat.descFactorial_eq_prod_range]
  push_cast
  have hconst : ((S.card : ℝ) / 2) ^ t = ∏ _i ∈ Finset.range t, ((S.card : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h1 : S.card ≤ 2 * (S.card - i) := by omega
  have h2 : (S.card : ℝ) ≤ 2 * ((S.card - i : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

/-- Perturbation lower bound on `|centRem h (a * u)|`:
if `u ∣ M`, `a ∤ M`, `a ≥ 2`, and `4 * |h - M| ≤ u`, then `3 * u ≤ 4 * |centRem h (a * u)|`. -/
lemma centRem_perturb_lb {h M : ℤ} {a u : ℕ} (ha : 2 ≤ a) (hu : 0 < u)
    (hM_dvd_u : (u : ℤ) ∣ M) (hM_ndvd : ¬ ((a : ℤ) ∣ M))
    (hclose : 4 * |h - M| ≤ (u : ℤ)) :
    3 * (u : ℤ) ≤ 4 * |centRem h (a * u)| := by
  have hd_pos : 0 < a * u := Nat.mul_pos (by omega) hu
  have h2u : 2 * (u : ℤ) ≤ ((a * u : ℕ) : ℤ) := by
    have : 2 * u ≤ a * u := Nat.mul_le_mul_right u ha
    exact_mod_cast this
  -- Show `(u : ℤ) ≤ |centRem M (a * u)|`
  have hrM_ge : (u : ℤ) ≤ |centRem M (a * u)| := by
    have hd_dvd : ((a * u : ℕ) : ℤ) ∣ (M - centRem M (a * u)) := centRem_dvd_sub hd_pos
    have hu_dvd_d : (u : ℤ) ∣ ((a * u : ℕ) : ℤ) := by
      push_cast; exact dvd_mul_left (u : ℤ) (a : ℤ)
    have hu_dvd_sub : (u : ℤ) ∣ (M - centRem M (a * u)) := dvd_trans hu_dvd_d hd_dvd
    have hu_dvd_rM : (u : ℤ) ∣ centRem M (a * u) := by
      have : centRem M (a * u) = M - (M - centRem M (a * u)) := by ring
      rw [this]; exact dvd_sub hM_dvd_u hu_dvd_sub
    have hrM_ne : centRem M (a * u) ≠ 0 := by
      intro h0
      have hd_dvd_M : ((a * u : ℕ) : ℤ) ∣ M := (centRem_eq_zero_iff hd_pos).mp h0
      have ha_dvd_d : (a : ℤ) ∣ ((a * u : ℕ) : ℤ) := by
        push_cast; exact dvd_mul_right (a : ℤ) (u : ℤ)
      exact hM_ndvd (dvd_trans ha_dvd_d hd_dvd_M)
    rcases hu_dvd_rM with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro h0; subst h0; simp at hq; exact hrM_ne hq
    rw [hq, abs_mul, abs_of_pos (Int.natCast_pos.mpr hu)]
    have hq1 : 1 ≤ |q| := Int.one_le_abs hq_ne
    nlinarith
  -- Compare `r = centRem h (a * u)` with `r' = centRem M (a * u)`
  set d := a * u
  set r := centRem h d
  set r' := centRem M d
  have hsub_dvd : (d : ℤ) ∣ ((h - M) - (r - r')) := by
    have h1 : (d : ℤ) ∣ (h - r) := centRem_dvd_sub hd_pos
    have h2 : (d : ℤ) ∣ (M - r') := centRem_dvd_sub hd_pos
    have heq : (h - M) - (r - r') = (h - r) - (M - r') := by ring
    rw [heq]; exact dvd_sub h1 h2
  rcases hsub_dvd with ⟨k, hk⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [mul_zero] at hk
    have hr_eq : r = r' + (h - M) := by omega
    have htri : |r'| - |h - M| ≤ |r| := by
      have : |r'| ≤ |r| + |-(h - M)| := by
        have : r' = r + -(h - M) := by omega
        rw [this]; exact abs_add_le _ _
      rw [abs_neg] at this; omega
    omega
  · have hdk : (d : ℤ) ≤ |(d : ℤ) * k| := by
      rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hd_pos)]
      have : 1 ≤ |k| := Int.one_le_abs hk0
      nlinarith
    have hdiff : |(d : ℤ) * k| ≤ |h - M| + |r - r'| := by
      rw [← hk]; exact abs_sub _ _
    have hrr' : |r - r'| ≤ |r| + |r'| := abs_sub _ _
    have hr'_le : 2 * |r'| ≤ (d : ℤ) := two_mul_abs_centRem_le hd_pos
    omega

/-- Larsen's pigeonhole lemma on `t`-subsets of `Q_i`:
if fewer than half of the `t`-subsets of `Q_i` have `|centRem h (∏ T)| > y^(t-2)`,
then there exist `G₀ ⊆ Q_i` with `3 * G₀.card ≥ Q_i.card` and an integer `M` with
`|h - M| ≤ y^(t - 2)` divisible by every `q ∈ G₀`. -/
lemma exists_common_multiple_of_good {Qi : Finset ℕ} {t y : ℕ} {h : ℤ}
    (ht : 2 ≤ t) (hy : 2 < y) (hQi_ge : ∀ q ∈ Qi, y ≤ q) (hQi_card : 6 * t ≤ Qi.card)
    (hbad : 2 * ((Qi.powersetCard t).filter
        (fun T => (y : ℤ) ^ (t - 2) < |centRem h (∏ q ∈ T, q)|)).card <
      (Qi.powersetCard t).card) :
    ∃ (G0 : Finset ℕ) (M : ℤ), G0 ⊆ Qi ∧ Qi.card ≤ 3 * G0.card ∧
      |h - M| ≤ (y : ℤ) ^ (t - 2) ∧ ∀ q ∈ G0, (q : ℤ) ∣ M := by
  let S := Qi.powersetCard t
  let Bad := S.filter (fun T => (y : ℤ) ^ (t - 2) < |centRem h (∏ q ∈ T, q)|)
  let Good := S.filter (fun T => ¬ ((y : ℤ) ^ (t - 2) < |centRem h (∏ q ∈ T, q)|))
  have hpart : Bad.card + Good.card = S.card := by
    have hdj : Disjoint Bad Good := by
      rw [Finset.disjoint_left]; intro T h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hun : Bad ∪ Good = S := by
      ext T; simp only [Bad, Good, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdj, hun]
  have hgood_gt : S.card < 2 * Good.card := by
    change 2 * Bad.card < S.card at hbad
    omega
  let S1 := Qi.powersetCard (t - 1)
  -- Double count pairs `(U, q)` with `U ∈ S1`, `q ∈ Qi \ U`, `insert q U ∈ Good`
  let deg : Finset ℕ → ℕ := fun U => ((Qi \ U).filter (fun q => insert q U ∈ Good)).card
  have hdouble : ∑ U ∈ S1, deg U = t * Good.card := by
    have h1 : ∑ U ∈ S1, deg U =
        ∑ U ∈ S1, ∑ q ∈ Qi \ U, if insert q U ∈ Good then 1 else 0 := by
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp only [deg]; rw [Finset.card_filter]
    have h2 : ∑ U ∈ S1, ∑ q ∈ Qi \ U, (if insert q U ∈ Good then 1 else 0) =
        ∑ T ∈ Good, ∑ q ∈ T, (1 : ℕ) := by
      -- Bijection `(U, q) ↦ (insert q U, q)` with inverse `(T, q) ↦ (T.erase q, q)`
      have hsL : ∑ U ∈ S1, ∑ q ∈ Qi \ U, (if insert q U ∈ Good then 1 else 0) =
          ∑ x ∈ S1.sigma (fun U => Qi \ U), (if insert x.2 x.1 ∈ Good then 1 else 0) :=
        Finset.sum_sigma' S1 (fun U => Qi \ U) (fun U q => if insert q U ∈ Good then 1 else 0)
      have hsR : ∑ T ∈ Good, ∑ _q ∈ T, (1 : ℕ) = ∑ x ∈ Good.sigma (fun T => T), (1 : ℕ) :=
        Finset.sum_sigma' Good (fun T => T) (fun _ _ => 1)
      rw [hsL, hsR]
      have hlhs : ∑ x ∈ S1.sigma (fun U => Qi \ U), (if insert x.2 x.1 ∈ Good then 1 else 0) =
          ∑ x ∈ (S1.sigma (fun U => Qi \ U)).filter (fun x => insert x.2 x.1 ∈ Good), 1 := by
        rw [Finset.sum_filter]
      rw [hlhs]
      refine Finset.sum_bij (fun x _ => ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_sdiff] at hx ⊢
        exact ⟨hx.2, Finset.mem_insert_self _ _⟩
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_sdiff] at hx1 hx2
        have hq : x1.2 = x2.2 := by
          have := congr_arg Sigma.snd heq; simpa using this
        have hins : insert x1.2 x1.1 = insert x2.2 x2.1 := by
          have := congr_arg Sigma.fst heq; simpa using this
        have hU : x1.1 = x2.1 := by
          rw [← Finset.erase_insert hx1.1.2.2, ← Finset.erase_insert hx2.1.2.2, hins, hq]
        exact Sigma.ext hU (heq_of_eq hq)
      · intro y hy
        simp only [Finset.mem_sigma] at hy
        refine ⟨⟨y.1.erase y.2, y.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_sdiff,
            Finset.mem_powersetCard, S1]
          have hyG : y.1 ∈ Good := hy.1
          have hyS : y.1 ∈ S := (Finset.mem_filter.mp hyG).1
          have ⟨hySub, hyCard⟩ := Finset.mem_powersetCard.mp hyS
          refine ⟨⟨⟨Finset.Subset.trans (Finset.erase_subset _ _) hySub, ?_⟩,
              ⟨hySub hy.2, Finset.notMem_erase _ _⟩⟩, ?_⟩
          · rw [Finset.card_erase_of_mem hy.2, hyCard]
          · rwa [Finset.insert_erase hy.2]
        · exact Sigma.ext (Finset.insert_erase hy.2) HEq.rfl
      · intro _ _; rfl
    rw [h1, h2]
    have h3 : ∑ T ∈ Good, ∑ _q ∈ T, (1 : ℕ) = ∑ T ∈ Good, t := by
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTS : T ∈ S := (Finset.mem_filter.mp hT).1
      rw [Finset.sum_const, smul_eq_mul, mul_one, (Finset.mem_powersetCard.mp hTS).2]
    rw [h3, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Binomial identity: `t * S.card = (Qi.card - (t - 1)) * S1.card`
  have hbinom : t * S.card = (Qi.card - (t - 1)) * S1.card := by
    simp only [S, S1, Finset.card_powersetCard]
    have h1 : Qi.card.choose t * t = Qi.card.choose (t - 1) * (Qi.card - (t - 1)) := by
      have hts : t = (t - 1) + 1 := by omega
      have h2 := Nat.choose_succ_right_eq Qi.card (t - 1)
      rw [← hts] at h2
      exact h2
    linarith
  have hsum_gt : (Qi.card - (t - 1)) * S1.card < ∑ U ∈ S1, 2 * deg U := by
    rw [← Finset.mul_sum, hdouble]
    have ht_pos : 0 < t := by omega
    nlinarith
  have hS1_ne : S1.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos (by omega)
  -- Pick `U0 ∈ S1` with `Qi.card - (t - 1) < 2 * deg U0`
  have hexU : ∃ U0 ∈ S1, Qi.card - (t - 1) < 2 * deg U0 := by
    by_contra hall
    push Not at hall
    have hle : ∑ U ∈ S1, 2 * deg U ≤ ∑ _U ∈ S1, (Qi.card - (t - 1)) :=
      Finset.sum_le_sum hall
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
    omega
  obtain ⟨U0, hU0, hdegU0⟩ := hexU
  let G0 := (Qi \ U0).filter (fun q => insert q U0 ∈ Good)
  have hG0_sub : G0 ⊆ Qi := Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
  have hG0_card : Qi.card ≤ 3 * G0.card := by
    change Qi.card - (t - 1) < 2 * G0.card at hdegU0
    omega
  have hG0_ne : G0.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨q0, hq0⟩ := hG0_ne
  let P0 : ℕ := ∏ q ∈ U0, q
  have hU0_spec := Finset.mem_powersetCard.mp hU0
  have hP0_ge : y ^ (t - 1) ≤ P0 := by
    calc y ^ (t - 1) = ∏ _q ∈ U0, y := by rw [Finset.prod_const, hU0_spec.2]
      _ ≤ ∏ q ∈ U0, q := Finset.prod_le_prod fun q hq => hQi_ge q (hU0_spec.1 hq)
  have hP0_pos : 0 < P0 := lt_of_lt_of_le (pow_pos (by omega) _) hP0_ge
  have hq0_spec := Finset.mem_filter.mp hq0
  have hq0_notU0 : q0 ∉ U0 := (Finset.mem_sdiff.mp hq0_spec.1).2
  have hq0_pos : 0 < q0 := lt_of_lt_of_le (by omega) (hQi_ge q0 (hG0_sub hq0))
  let M : ℤ := h - centRem h (q0 * P0)
  have hM_close : |h - M| ≤ (y : ℤ) ^ (t - 2) := by
    have heq : h - M = centRem h (q0 * P0) := by dsimp only [M]; ring
    rw [heq]
    have hprod : ∏ q ∈ insert q0 U0, q = q0 * P0 := Finset.prod_insert hq0_notU0
    have hng := (Finset.mem_filter.mp hq0_spec.2).2
    rw [hprod] at hng
    exact not_lt.mp hng
  have hP0_dvd_M : (P0 : ℤ) ∣ M := by
    have hd : ((q0 * P0 : ℕ) : ℤ) ∣ (h - centRem h (q0 * P0)) :=
      centRem_dvd_sub (Nat.mul_pos hq0_pos hP0_pos)
    exact dvd_trans (by push_cast; exact dvd_mul_left _ _) hd
  refine ⟨G0, M, hG0_sub, hG0_card, hM_close, ?_⟩
  intro q hq
  have hq_spec := Finset.mem_filter.mp hq
  have hq_notU0 : q ∉ U0 := (Finset.mem_sdiff.mp hq_spec.1).2
  have hq_pos : 0 < q := lt_of_lt_of_le (by omega) (hQi_ge q (hG0_sub hq))
  let Mq : ℤ := h - centRem h (q * P0)
  have hMq_close : |h - Mq| ≤ (y : ℤ) ^ (t - 2) := by
    have heq : h - Mq = centRem h (q * P0) := by dsimp only [Mq]; ring
    rw [heq]
    have hprod : ∏ r ∈ insert q U0, r = q * P0 := Finset.prod_insert hq_notU0
    have hng := (Finset.mem_filter.mp hq_spec.2).2
    rw [hprod] at hng
    exact not_lt.mp hng
  have hqP0_dvd_Mq : ((q * P0 : ℕ) : ℤ) ∣ Mq :=
    centRem_dvd_sub (Nat.mul_pos hq_pos hP0_pos)
  have hP0_dvd_Mq : (P0 : ℤ) ∣ Mq :=
    dvd_trans (by push_cast; exact dvd_mul_left _ _) hqP0_dvd_Mq
  have hP0_dvd_diff : (P0 : ℤ) ∣ (M - Mq) := dvd_sub hP0_dvd_M hP0_dvd_Mq
  have hdiff_lt : |M - Mq| < (P0 : ℤ) := by
    have htri : |M - Mq| ≤ |h - M| + |h - Mq| := by
      have : M - Mq = -(h - M) + (h - Mq) := by ring
      rw [this]; exact le_trans (abs_add_le _ _) (by rw [abs_neg])
    have h2y : 2 * (y : ℤ) ^ (t - 2) < (y : ℤ) ^ (t - 1) := by
      have hts : t - 1 = (t - 2) + 1 := by omega
      rw [hts, pow_succ]
      have hy_pos : (0 : ℤ) < (y : ℤ) ^ (t - 2) := pow_pos (by omega) _
      nlinarith
    have hP0_cast : (y : ℤ) ^ (t - 1) ≤ (P0 : ℤ) := by exact_mod_cast hP0_ge
    omega
  have hMeq : M = Mq := by
    rcases hP0_dvd_diff with ⟨c, hc⟩
    rcases eq_or_ne c 0 with rfl | hc0
    · simp at hc; omega
    · exfalso
      have h1 : (P0 : ℤ) ≤ |(P0 : ℤ) * c| := by
        rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hP0_pos)]
        have : 1 ≤ |c| := Int.one_le_abs hc0
        nlinarith
      rw [← hc] at h1; omega
  rw [hMeq]
  exact dvd_trans (by push_cast; exact dvd_mul_right _ _) hqP0_dvd_Mq

/-! ### Generalized Larsen Circle Method Data and Core Theorem -/

/-- Structural data for Generalized Larsen (2026) Theorem 4 at exponent `e ≥ 2`,
with prime scales `x : Fin s → ℕ` and `y i = (x i)^e`. -/
structure CircleMethodData where
  e : ℕ
  he : 2 ≤ e
  s : ℕ
  hs : 1 ≤ s
  x : Fin s → ℕ
  hx_step : ∀ i : Fin s, ∀ hi : i.1 + 1 < s, 2 * x i ≤ x ⟨i.1 + 1, hi⟩
  Q : Fin s → Finset ℕ
  hQ_mem : ∀ i, ∀ q ∈ Q i, (x i) ^ e ≤ q ∧ q < (2 * x i) ^ e
  hQ_card_lb : ∀ i, (x i : ℝ) / (10 * Real.log (x i : ℝ)) ≤ ((Q i).card : ℝ)
  hQ_card_ub : ∀ i, (Q i).card ≤ x i
  hQ_coprime : ∀ i j, ∀ q1 ∈ Q i, ∀ q2 ∈ Q j, q1 ≠ q2 → Nat.Coprime q1 q2
  B : Finset ℕ
  E : Finset ℕ
  D : Finset ℕ
  h1_mem_B : 1 ∈ B
  hB_pos : ∀ b ∈ B, 0 < b
  hB_coprime : ∀ b ∈ B, ∀ i, ∀ q ∈ Q i, Nat.Coprime b q
  hE_sub_B : E ⊆ B
  hE_small : ∀ b ∈ B, b < ((x ⟨0, hs⟩) ^ e) ^ 2 → b ∈ E
  hB_le_z : ∀ b ∈ B, b ≤ 4 * (x ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) ^ e
  hD_eq : ∀ d : ℕ, d ∈ D ↔
    d ∉ E ∧ ∃ b ∈ B, ∃ S ⊆ Finset.univ.biUnion Q, d = b * ∏ q ∈ S, q
  m : ℕ
  hm_pos : 0 < m
  hm_eq_lcm : ∀ n : ℕ, (∀ d ∈ D, d ∣ n) ↔ m ∣ n
  r_target : ℤ
  α : ℝ
  hα : 1 < α
  hw_eq : w D = α * ((r_target : ℝ) / (m : ℝ))

namespace CircleMethodData

variable (C : CircleMethodData)

def i0 : Fin C.s := ⟨0, C.hs⟩
def iLast : Fin C.s := ⟨C.s - 1, Nat.sub_lt C.hs Nat.one_pos⟩
def x0 : ℕ := C.x C.i0
def y (i : Fin C.s) : ℕ := (C.x i) ^ C.e
def y0 : ℕ := C.y C.i0
def t : ℕ := 10 * C.e
def QAll : Finset ℕ := Finset.univ.biUnion C.Q
def QLe (i : Fin C.s) : Finset ℕ := (Finset.univ.filter (fun j : Fin C.s => j.1 ≤ i.1)).biUnion C.Q
def R (i : Fin C.s) : ℕ := ∏ q ∈ C.QLe i, q
noncomputable def cAlpha : ℝ := 8 * (C.α - 1) / C.α ^ 2
def r2 : ℕ := Nat.sqrt C.x0
def r4 : ℕ := Nat.sqrt C.r2
def r8 : ℕ := Nat.sqrt C.r4
def H1 : ℕ := C.x0 ^ (C.e - 1) * C.r2 * C.r8

lemma cAlpha_pos : 0 < C.cAlpha := by
  unfold cAlpha
  have h1 : 0 < C.α - 1 := by linarith [C.hα]
  have h2 : 0 < C.α := by linarith [C.hα]
  positivity

lemma x_ge_pow_two (i : Fin C.s) : 2 ^ i.1 * C.x0 ≤ C.x i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp [x0, i0]
  | succ k ih =>
    have hk' : k < C.s := Nat.lt_of_succ_lt hk
    have hstep := C.hx_step ⟨k, hk'⟩ hk
    have hprev := ih hk'
    calc 2 ^ (k + 1) * C.x0 = 2 * (2 ^ k * C.x0) := by ring
      _ ≤ 2 * C.x ⟨k, hk'⟩ := Nat.mul_le_mul_left 2 hprev
      _ ≤ C.x ⟨k + 1, hk⟩ := hstep

lemma x_mono {i j : Fin C.s} (hij : i.1 ≤ j.1) : C.x i ≤ C.x j := by
  rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩; dsimp only at hij
  induction b, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hka ih =>
    have hk : k < C.s := Nat.lt_of_succ_lt hb
    have h1 := ih hk
    have h2 := C.hx_step ⟨k, hk⟩ hb
    dsimp only at h2
    omega

lemma y_mono {i j : Fin C.s} (hij : i.1 ≤ j.1) : C.y i ≤ C.y j :=
  Nat.pow_le_pow_left (C.x_mono hij) C.e

lemma x_pos (hx0 : 2 ≤ C.x0) (i : Fin C.s) : 2 ≤ C.x i :=
  le_trans (le_trans hx0 (Nat.le_mul_of_pos_left C.x0 (pow_pos two_pos i.1))) (C.x_ge_pow_two i)

lemma y_ge_four (hx0 : 2 ≤ C.x0) (i : Fin C.s) : 4 ≤ C.y i := by
  unfold y
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ (C.x i) ^ 2 := Nat.pow_le_pow_left (C.x_pos hx0 i) 2
    _ ≤ (C.x i) ^ C.e := Nat.pow_le_pow_right (by have := C.x_pos hx0 i; omega) C.he

lemma QAll_ge_y0 {q : ℕ} (hq : q ∈ C.QAll) : C.y0 ≤ q := by
  rw [QAll, Finset.mem_biUnion] at hq
  rcases hq with ⟨i, _, hqi⟩
  exact le_trans (C.y_mono (Nat.zero_le i.1)) (C.hQ_mem i q hqi).1

lemma QAll_gt_one (hx0 : 2 ≤ C.x0) {q : ℕ} (hq : q ∈ C.QAll) : 1 < q := by
  have h1 := C.QAll_ge_y0 hq
  have h2 := C.y_ge_four hx0 C.i0
  change 4 ≤ C.y0 at h2
  omega

lemma QAll_coprime {q1 q2 : ℕ} (h1 : q1 ∈ C.QAll) (h2 : q2 ∈ C.QAll) (hne : q1 ≠ q2) :
    Nat.Coprime q1 q2 := by
  rw [QAll, Finset.mem_biUnion] at h1 h2
  rcases h1 with ⟨i, _, hi⟩
  rcases h2 with ⟨j, _, hj⟩
  exact C.hQ_coprime i j q1 hi q2 hj hne

lemma B_coprime_QAll {b q : ℕ} (hb : b ∈ C.B) (hq : q ∈ C.QAll) : Nat.Coprime b q := by
  rw [QAll, Finset.mem_biUnion] at hq
  rcases hq with ⟨i, _, hi⟩
  exact C.hB_coprime b hb i q hi

lemma Q_disjoint {i j : Fin C.s} (hne : i ≠ j) : Disjoint (C.Q i) (C.Q j) := by
  rw [Finset.disjoint_left]
  intro q hqi hqj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have h1 := (C.hQ_mem i q hqi).2
    have h2 := (C.hQ_mem j q hqj).1
    have hstep : 2 * C.x i ≤ C.x j := by
      have hi1 : i.1 + 1 < C.s := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j.2
      exact le_trans (C.hx_step i hi1) (C.x_mono (Nat.succ_le_of_lt hlt))
    have hpow : (2 * C.x i) ^ C.e ≤ (C.x j) ^ C.e := Nat.pow_le_pow_left hstep C.e
    omega
  · have h1 := (C.hQ_mem j q hqj).2
    have h2 := (C.hQ_mem i q hqi).1
    have hstep : 2 * C.x j ≤ C.x i := by
      have hj1 : j.1 + 1 < C.s := lt_of_le_of_lt (Nat.succ_le_of_lt hgt) i.2
      exact le_trans (C.hx_step j hj1) (C.x_mono (Nat.succ_le_of_lt hgt))
    have hpow : (2 * C.x j) ^ C.e ≤ (C.x i) ^ C.e := Nat.pow_le_pow_left hstep C.e
    omega

/-- Any `b ∈ B` and nonempty `S ⊆ QAll` gives `b * ∏ q ∈ S, q ∈ D`. -/
lemma mul_prod_mem_D (hx0 : 2 ≤ C.x0) {b : ℕ} (hb : b ∈ C.B)
    {S : Finset ℕ} (hS : S ⊆ C.QAll) (hSne : S.Nonempty) :
    b * ∏ q ∈ S, q ∈ C.D := by
  rw [C.hD_eq]
  refine ⟨?_, b, hb, S, hS, rfl⟩
  intro hE
  have hB : b * ∏ q ∈ S, q ∈ C.B := C.hE_sub_B hE
  obtain ⟨q0, hq0⟩ := hSne
  have hcop : Nat.Coprime (b * ∏ q ∈ S, q) q0 := C.B_coprime_QAll hB (hS hq0)
  have hdvd : q0 ∣ b * ∏ q ∈ S, q := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq0) b
  have hdvd1 : q0 ∣ 1 := hcop.symm.dvd_of_dvd_mul_left (by simpa using hdvd)
  have hq1 : q0 = 1 := Nat.dvd_one.mp hdvd1
  have := C.QAll_gt_one hx0 (hS hq0)
  omega

/-- Every element of `D` is at least `y0`. -/
lemma D_ge_y0 (hx0 : 2 ≤ C.x0) {d : ℕ} (hd : d ∈ C.D) : C.y0 ≤ d := by
  rw [C.hD_eq] at hd
  rcases hd with ⟨hnE, b, hb, S, hS, rfl⟩
  by_cases hSne : S.Nonempty
  · obtain ⟨q0, hq0⟩ := hSne
    have hq_ge : C.y0 ≤ q0 := C.QAll_ge_y0 (hS hq0)
    have hprod_ge : q0 ≤ ∏ q ∈ S, q := by
      rw [← Finset.mul_prod_erase _ _ hq0]
      exact Nat.le_mul_of_pos_right q0 (Finset.prod_pos fun q hq =>
        lt_trans Nat.zero_lt_one (C.QAll_gt_one hx0 (hS (Finset.mem_erase.mp hq).2)))
    exact le_trans hq_ge (le_trans hprod_ge (Nat.le_mul_of_pos_left _ (C.hB_pos b hb)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.prod_empty, mul_one] at hnE ⊢
    by_contra hlt
    push Not at hlt
    have hlt2 : b < C.y0 ^ 2 := lt_of_lt_of_le hlt (Nat.le_self_pow (by omega : 2 ≠ 0) C.y0)
    exact hnE (C.hE_small b hb hlt2)

lemma D_pos (hx0 : 2 ≤ C.x0) {d : ℕ} (hd : d ∈ C.D) : 0 < d :=
  lt_of_lt_of_le (lt_of_lt_of_le (by omega) (C.y_ge_four hx0 C.i0)) (C.D_ge_y0 hx0 hd)

lemma D_dvd_m {d : ℕ} (hd : d ∈ C.D) : d ∣ C.m :=
  (C.hm_eq_lcm C.m).mpr dvd_rfl d hd

/-- Product factorization bound for `∑_{d ∈ D} d^{-3}` (Larsen p. 6–7). -/
lemma sum_inv_cube_D_le (hx0 : 4 ≤ C.x0) :
    ∑ d ∈ C.D, (1 : ℝ) / (d : ℝ) ^ 3 ≤ 12 / (C.x0 : ℝ) ^ (3 * C.e - 1) := by
  have hx02 : 2 ≤ C.x0 := by omega
  have hdisj : Disjoint C.D C.E := by
    rw [Finset.disjoint_left]
    intro d hd hE; exact ((C.hD_eq d).mp hd).1 hE
  -- Every `d ∈ D ∪ E` is `b * ∏ S` for unique `(b, S) ∈ B ×ˢ QAll.powerset`
  let prodMap : ℕ × Finset ℕ → ℕ := fun p => p.1 * ∏ q ∈ p.2, q
  have hinj : Set.InjOn prodMap ((C.B ×ˢ C.QAll.powerset : Finset _) : Set _) := by
    rintro ⟨b1, S1⟩ h1 ⟨b2, S2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at h1 h2
    dsimp only [prodMap] at heq
    have hcop1 : Nat.Coprime b1 (∏ q ∈ S2, q) :=
      Nat.Coprime.prod_right fun q hq => C.B_coprime_QAll h1.1 (h2.2 hq)
    have hcop2 : Nat.Coprime b2 (∏ q ∈ S1, q) :=
      Nat.Coprime.prod_right fun q hq => C.B_coprime_QAll h2.1 (h1.2 hq)
    have hb12 : b1 ∣ b2 := hcop1.dvd_of_dvd_mul_right ⟨∏ q ∈ S1, q, heq.symm⟩
    have hb21 : b2 ∣ b1 := hcop2.dvd_of_dvd_mul_right ⟨∏ q ∈ S2, q, heq⟩
    have hb : b1 = b2 := Nat.dvd_antisymm hb12 hb21
    subst hb
    have hP : ∏ q ∈ S1, q = ∏ q ∈ S2, q := Nat.eq_of_mul_eq_mul_left (C.hB_pos b1 h1.1) heq
    have hS : S1 = S2 := prod_coprime_inj (fun q hq => C.QAll_gt_one hx02 hq)
      (fun q1 hq1 q2 hq2 hne => C.QAll_coprime hq1 hq2 hne)
      (Finset.mem_powerset.mpr h1.2) (Finset.mem_powerset.mpr h2.2) hP
    exact Prod.ext rfl hS
  have himg : (C.B ×ˢ C.QAll.powerset).image prodMap = C.D ∪ C.E := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_powerset, Finset.mem_union]
    constructor
    · rintro ⟨⟨b, S⟩, ⟨hb, hS⟩, rfl⟩
      by_cases hdE : prodMap (b, S) ∈ C.E
      · exact Or.inr hdE
      · exact Or.inl ((C.hD_eq _).mpr ⟨hdE, b, hb, S, hS, rfl⟩)
    · rintro (hd | hd)
      · rcases (C.hD_eq d).mp hd with ⟨_, b, hb, S, hS, rfl⟩
        exact ⟨(b, S), ⟨hb, hS⟩, rfl⟩
      · exact ⟨(d, ∅), ⟨C.hE_sub_B hd, Finset.empty_subset _⟩, by simp [prodMap]⟩
  have hsum_union : ∑ d ∈ C.D, (1 : ℝ) / (d : ℝ) ^ 3 + ∑ d ∈ C.E, (1 : ℝ) / (d : ℝ) ^ 3 =
      (∑ b ∈ C.B, (1 : ℝ) / (b : ℝ) ^ 3) * ∏ q ∈ C.QAll, (1 + (1 : ℝ) / (q : ℝ) ^ 3) := by
    rw [← Finset.sum_union hdisj, ← himg, Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    rw [Finset.sum_product, Finset.prod_one_add]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [prodMap]
    rw [Nat.cast_mul, mul_pow, ← one_div_mul_one_div]
    congr 1
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod, Finset.prod_pow]
  -- Rewrite `∑ D = ∑ (B \ E) + (∑ B) * (∏ (1 + q^{-3}) - 1)`
  have hsum_BE : ∑ b ∈ C.B, (1 : ℝ) / (b : ℝ) ^ 3 =
      ∑ b ∈ C.B \ C.E, (1 : ℝ) / (b : ℝ) ^ 3 + ∑ b ∈ C.E, (1 : ℝ) / (b : ℝ) ^ 3 := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset C.hE_sub_B]
  have hD_eq_sum : ∑ d ∈ C.D, (1 : ℝ) / (d : ℝ) ^ 3 =
      ∑ b ∈ C.B \ C.E, (1 : ℝ) / (b : ℝ) ^ 3 +
        (∑ b ∈ C.B, (1 : ℝ) / (b : ℝ) ^ 3) * ((∏ q ∈ C.QAll, (1 + (1 : ℝ) / (q : ℝ) ^ 3)) - 1) := by
    linarith
  -- Bound `∑_{q ∈ QAll} q^{-3} ≤ 2 / x0^(3e - 1)`
  have hQ_sum : ∑ q ∈ C.QAll, (1 : ℝ) / (q : ℝ) ^ 3 ≤ 2 / (C.x0 : ℝ) ^ (3 * C.e - 1) := by
    have hbi : ∑ q ∈ C.QAll, (1 : ℝ) / (q : ℝ) ^ 3 =
        ∑ i : Fin C.s, ∑ q ∈ C.Q i, (1 : ℝ) / (q : ℝ) ^ 3 := by
      unfold QAll
      exact Finset.sum_biUnion fun i _ j _ hne => C.Q_disjoint hne
    rw [hbi]
    have hterm_i : ∀ i : Fin C.s,
        ∑ q ∈ C.Q i, (1 : ℝ) / (q : ℝ) ^ 3 ≤
          (1 / (C.x0 : ℝ) ^ (3 * C.e - 1)) * (1 / 2 : ℝ) ^ i.1 := by
      intro i
      have hxi_pos : (0 : ℝ) < (C.x i : ℝ) := by have := C.x_pos hx02 i; positivity
      have hq_le : ∀ q ∈ C.Q i, (1 : ℝ) / (q : ℝ) ^ 3 ≤ (1 : ℝ) / ((C.x i : ℝ) ^ C.e) ^ 3 := by
        intro q hq
        have hq1 : (C.x i) ^ C.e ≤ q := (C.hQ_mem i q hq).1
        have hqr : (C.x i : ℝ) ^ C.e ≤ (q : ℝ) := by exact_mod_cast hq1
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hqr 3)
      have h1 : ∑ q ∈ C.Q i, (1 : ℝ) / (q : ℝ) ^ 3 ≤
          ((C.Q i).card : ℝ) * ((1 : ℝ) / ((C.x i : ℝ) ^ C.e) ^ 3) := by
        calc ∑ q ∈ C.Q i, (1 : ℝ) / (q : ℝ) ^ 3
            ≤ ∑ _q ∈ C.Q i, (1 : ℝ) / ((C.x i : ℝ) ^ C.e) ^ 3 := Finset.sum_le_sum hq_le
          _ = ((C.Q i).card : ℝ) * ((1 : ℝ) / ((C.x i : ℝ) ^ C.e) ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((C.Q i).card : ℝ) ≤ (C.x i : ℝ) := by exact_mod_cast C.hQ_card_ub i
      have h2 : ((C.Q i).card : ℝ) * ((1 : ℝ) / ((C.x i : ℝ) ^ C.e) ^ 3) ≤
          1 / (C.x i : ℝ) ^ (3 * C.e - 1) := by
        have hpow_eq : ((C.x i : ℝ) ^ C.e) ^ 3 = (C.x i : ℝ) * (C.x i : ℝ) ^ (3 * C.e - 1) := by
          rw [← pow_mul, ← _root_.pow_succ']
          congr 1; have := C.he; omega
        rw [hpow_eq]
        calc ((C.Q i).card : ℝ) * (1 / ((C.x i : ℝ) * (C.x i : ℝ) ^ (3 * C.e - 1)))
            ≤ (C.x i : ℝ) * (1 / ((C.x i : ℝ) * (C.x i : ℝ) ^ (3 * C.e - 1))) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = 1 / (C.x i : ℝ) ^ (3 * C.e - 1) := by field_simp [hxi_pos.ne']
      have h3 : (2 : ℝ) ^ i.1 * (C.x0 : ℝ) ^ (3 * C.e - 1) ≤ (C.x i : ℝ) ^ (3 * C.e - 1) := by
        have hxi_ge : (2 : ℝ) ^ i.1 * (C.x0 : ℝ) ≤ (C.x i : ℝ) := by exact_mod_cast C.x_ge_pow_two i
        have hpow := pow_le_pow_left₀ (by positivity) hxi_ge (3 * C.e - 1)
        rw [mul_pow] at hpow
        have h2pow : (2 : ℝ) ^ i.1 ≤ ((2 : ℝ) ^ i.1) ^ (3 * C.e - 1) :=
          le_self_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by have := C.he; omega)
        calc (2 : ℝ) ^ i.1 * (C.x0 : ℝ) ^ (3 * C.e - 1)
            ≤ ((2 : ℝ) ^ i.1) ^ (3 * C.e - 1) * (C.x0 : ℝ) ^ (3 * C.e - 1) :=
              mul_le_mul_of_nonneg_right h2pow (by positivity)
          _ ≤ (C.x i : ℝ) ^ (3 * C.e - 1) := hpow
      have h4 : 1 / (C.x i : ℝ) ^ (3 * C.e - 1) ≤
          (1 / (C.x0 : ℝ) ^ (3 * C.e - 1)) * (1 / 2 : ℝ) ^ i.1 := by
        have hrew : (1 / (C.x0 : ℝ) ^ (3 * C.e - 1)) * (1 / 2 : ℝ) ^ i.1 =
            1 / ((2 : ℝ) ^ i.1 * (C.x0 : ℝ) ^ (3 * C.e - 1)) := by
          rw [one_div_pow]; ring
        rw [hrew]
        exact one_div_le_one_div_of_le (by positivity) h3
      exact le_trans h1 (le_trans h2 h4)
    calc ∑ i : Fin C.s, ∑ q ∈ C.Q i, (1 : ℝ) / (q : ℝ) ^ 3
        ≤ ∑ i : Fin C.s, (1 / (C.x0 : ℝ) ^ (3 * C.e - 1)) * (1 / 2 : ℝ) ^ i.1 :=
          Finset.sum_le_sum fun i _ => hterm_i i
      _ = (1 / (C.x0 : ℝ) ^ (3 * C.e - 1)) * ∑ i : Fin C.s, (1 / 2 : ℝ) ^ i.1 := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (C.x0 : ℝ) ^ (3 * C.e - 1)) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ k) C.s]
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ C.s := by positivity
          have hrew : ((1 / 2 : ℝ) ^ C.s - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ C.s := by ring
          linarith
      _ = 2 / (C.x0 : ℝ) ^ (3 * C.e - 1) := by ring
  -- `2 / x0^(3e - 1) ≤ 1/2` since `x0 ≥ 4` and `3e - 1 ≥ 5`
  have hQ_small : 2 / (C.x0 : ℝ) ^ (3 * C.e - 1) ≤ 1 / 2 := by
    have hpow : (4 : ℝ) ≤ (C.x0 : ℝ) ^ (3 * C.e - 1) := by
      have : 4 ≤ C.x0 ^ (3 * C.e - 1) := le_trans hx0 (Nat.le_self_pow (by have := C.he; omega) C.x0)
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hprod_sub : (∏ q ∈ C.QAll, (1 + (1 : ℝ) / (q : ℝ) ^ 3)) - 1 ≤
      4 / (C.x0 : ℝ) ^ (3 * C.e - 1) := by
    have h1 := prod_one_add_le_exp_sum C.QAll (fun q => (1 : ℝ) / (q : ℝ) ^ 3)
      (fun _ _ => by positivity)
    have h2 : Real.exp (∑ q ∈ C.QAll, (1 : ℝ) / (q : ℝ) ^ 3) ≤
        Real.exp (2 / (C.x0 : ℝ) ^ (3 * C.e - 1)) := Real.exp_le_exp.mpr hQ_sum
    have h3 := exp_sub_one_le_two_mul (by positivity : 0 ≤ 2 / (C.x0 : ℝ) ^ (3 * C.e - 1)) hQ_small
    have h4 : 2 * (2 / (C.x0 : ℝ) ^ (3 * C.e - 1)) = 4 / (C.x0 : ℝ) ^ (3 * C.e - 1) := by ring
    linarith
  have hB_sum : ∑ b ∈ C.B, (1 : ℝ) / (b : ℝ) ^ 3 ≤ 2 := sum_inv_cube_le_two C.B C.hB_pos
  have hB_nn : 0 ≤ ∑ b ∈ C.B, (1 : ℝ) / (b : ℝ) ^ 3 := Finset.sum_nonneg fun _ _ => by positivity
  have hBE_sum : ∑ b ∈ C.B \ C.E, (1 : ℝ) / (b : ℝ) ^ 3 ≤ 4 / (C.x0 : ℝ) ^ (3 * C.e - 1) := by
    have h1 : ∑ b ∈ C.B \ C.E, (1 : ℝ) / (b : ℝ) ^ 3 ≤ 4 / ((C.y0 ^ 2 : ℕ) : ℝ) ^ 2 := by
      refine sum_inv_cube_le_four_div_sq (C.B \ C.E) (M := C.y0 ^ 2) ?_ ?_
      · have := C.y_ge_four hx02 C.i0; change 4 ≤ C.y0 at this; nlinarith
      · intro b hb
        rw [Finset.mem_sdiff] at hb
        by_contra hlt; push Not at hlt
        exact hb.2 (C.hE_small b hb.1 hlt)
    have h2 : (C.x0 : ℝ) ^ (3 * C.e - 1) ≤ ((C.y0 ^ 2 : ℕ) : ℝ) ^ 2 := by
      have hx0_pos : 0 < C.x0 := by omega
      have hnat : C.x0 ^ (3 * C.e - 1) ≤ (C.y0 ^ 2) ^ 2 := by
        unfold y0 y x0
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right hx0_pos (by have := C.he; omega)
      exact_mod_cast hnat
    have h3 : 4 / ((C.y0 ^ 2 : ℕ) : ℝ) ^ 2 ≤ 4 / (C.x0 : ℝ) ^ (3 * C.e - 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
    exact le_trans h1 h3
  have hprod_ge1 : (1 : ℝ) ≤ ∏ q ∈ C.QAll, (1 + (1 : ℝ) / (q : ℝ) ^ 3) :=
    one_le_prod_real C.QAll _ fun q _ => by
      have hnn : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ) ^ 3 := by positivity
      linarith
  have hmul_le : (∑ b ∈ C.B, (1 : ℝ) / (b : ℝ) ^ 3) *
      ((∏ q ∈ C.QAll, (1 + (1 : ℝ) / (q : ℝ) ^ 3)) - 1) ≤
      2 * (4 / (C.x0 : ℝ) ^ (3 * C.e - 1)) :=
    mul_le_mul hB_sum hprod_sub (by linarith) (by norm_num)
  have h8 : 2 * (4 / (C.x0 : ℝ) ^ (3 * C.e - 1)) = 8 / (C.x0 : ℝ) ^ (3 * C.e - 1) := by ring
  have h12 : 4 / (C.x0 : ℝ) ^ (3 * C.e - 1) + 8 / (C.x0 : ℝ) ^ (3 * C.e - 1) =
      12 / (C.x0 : ℝ) ^ (3 * C.e - 1) := by ring
  linarith

/-! ### Range 1: Major arc `0 < |h| ≤ H1` has `(fTerm D α h).re > 0` -/

lemma H1_cube_mul_r8_le : C.H1 ^ 3 * C.r8 ≤ C.x0 ^ (3 * C.e - 1) := by
  have hr2 : C.r2 ^ 2 ≤ C.x0 := by unfold r2; simpa [sq] using Nat.sqrt_le C.x0
  have hr4 : C.r4 ^ 2 ≤ C.r2 := by unfold r4; simpa [sq] using Nat.sqrt_le C.r2
  have hr8 : C.r8 ^ 2 ≤ C.r4 := by unfold r8; simpa [sq] using Nat.sqrt_le C.r4
  have hr8_8 : C.r8 ^ 8 ≤ C.x0 := by
    calc C.r8 ^ 8 = ((C.r8 ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (C.r4 ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hr8 2) 2
      _ ≤ C.r2 ^ 2 := Nat.pow_le_pow_left hr4 2
      _ ≤ C.x0 := hr2
  have hcore8 : (C.r2 ^ 3 * C.r8 ^ 4) ^ 8 ≤ (C.x0 ^ 2) ^ 8 := by
    calc (C.r2 ^ 3 * C.r8 ^ 4) ^ 8
        = (C.r2 ^ 2) ^ 12 * (C.r8 ^ 8) ^ 4 := by ring
      _ ≤ C.x0 ^ 12 * C.x0 ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hr2 12) (Nat.pow_le_pow_left hr8_8 4)
      _ = (C.x0 ^ 2) ^ 8 := by ring
  have hcore : C.r2 ^ 3 * C.r8 ^ 4 ≤ C.x0 ^ 2 :=
    (Nat.pow_le_pow_iff_left (by omega : 8 ≠ 0)).mp hcore8
  have hexp : 3 * (C.e - 1) + 2 = 3 * C.e - 1 := by have := C.he; omega
  calc C.H1 ^ 3 * C.r8
      = C.x0 ^ (3 * (C.e - 1)) * (C.r2 ^ 3 * C.r8 ^ 4) := by unfold H1; ring
    _ ≤ C.x0 ^ (3 * (C.e - 1)) * C.x0 ^ 2 := Nat.mul_le_mul_left _ hcore
    _ = C.x0 ^ (3 * C.e - 1) := by rw [← pow_add, hexp]

lemma H1_mul_r8_le_y0 : C.H1 * C.r8 ≤ C.y0 := by
  have hr2 : C.r2 ^ 2 ≤ C.x0 := by unfold r2; simpa [sq] using Nat.sqrt_le C.x0
  have hr4 : C.r4 ^ 2 ≤ C.r2 := by unfold r4; simpa [sq] using Nat.sqrt_le C.r2
  have hr8 : C.r8 ^ 2 ≤ C.r4 := by unfold r8; simpa [sq] using Nat.sqrt_le C.r4
  have hr8_8 : C.r8 ^ 8 ≤ C.x0 := by
    calc C.r8 ^ 8 = ((C.r8 ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (C.r4 ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hr8 2) 2
      _ ≤ C.r2 ^ 2 := Nat.pow_le_pow_left hr4 2
      _ ≤ C.x0 := hr2
  have hcore8 : (C.r2 * C.r8 ^ 2) ^ 8 ≤ C.x0 ^ 8 := by
    calc (C.r2 * C.r8 ^ 2) ^ 8
        = (C.r2 ^ 2) ^ 4 * (C.r8 ^ 8) ^ 2 := by ring
      _ ≤ C.x0 ^ 4 * C.x0 ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hr2 4) (Nat.pow_le_pow_left hr8_8 2)
      _ = C.x0 ^ 6 := by ring
      _ ≤ C.x0 ^ 8 := by
          rcases eq_or_ne C.x0 0 with h0 | h0
          · simp [h0]
          · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (by omega)
  have hcore : C.r2 * C.r8 ^ 2 ≤ C.x0 :=
    (Nat.pow_le_pow_iff_left (by omega : 8 ≠ 0)).mp hcore8
  have hexp : C.e - 1 + 1 = C.e := by have := C.he; omega
  calc C.H1 * C.r8 = C.x0 ^ (C.e - 1) * (C.r2 * C.r8 ^ 2) := by unfold H1; ring
    _ ≤ C.x0 ^ (C.e - 1) * C.x0 := Nat.mul_le_mul_left _ hcore
    _ = C.y0 := by unfold y0 y x0; rw [← pow_succ, hexp]

theorem range1_re_pos (hr8 : 12000 < C.r8) {h : ℤ} (hh_le : |h| ≤ (C.H1 : ℤ)) :
    0 < (fTerm C.D C.α h).re := by
  have hx04 : 4 ≤ C.x0 := by
    have h1 : C.r8 ^ 8 ≤ C.x0 := by
      have hr2 : C.r2 ^ 2 ≤ C.x0 := by unfold r2; simpa [sq] using Nat.sqrt_le C.x0
      have hr4 : C.r4 ^ 2 ≤ C.r2 := by unfold r4; simpa [sq] using Nat.sqrt_le C.r2
      have hr8' : C.r8 ^ 2 ≤ C.r4 := by unfold r8; simpa [sq] using Nat.sqrt_le C.r4
      calc C.r8 ^ 8 = ((C.r8 ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ (C.r4 ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hr8' 2) 2
        _ ≤ C.r2 ^ 2 := Nat.pow_le_pow_left hr4 2
        _ ≤ C.x0 := hr2
    have h2 : 4 ≤ C.r8 ^ 8 := le_trans (by omega) (Nat.le_self_pow (by omega : 8 ≠ 0) C.r8)
    omega
  have hx02 : 2 ≤ C.x0 := by omega
  apply fTerm_re_pos C.D C.hα h _ _ (fun d hd => C.D_pos hx02 hd)
  · intro d hd
    have hd_ge : C.y0 ≤ d := C.D_ge_y0 hx02 hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (C.D_pos hx02 hd)
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have h100 : 100 * C.H1 ≤ C.y0 := by
      calc 100 * C.H1 ≤ C.r8 * C.H1 := Nat.mul_le_mul_right C.H1 (by omega)
        _ = C.H1 * C.r8 := mul_comm _ _
        _ ≤ C.y0 := C.H1_mul_r8_le_y0
    have hle_d : 100 * |h| ≤ (d : ℤ) := by
      have : 100 * C.H1 ≤ d := le_trans h100 hd_ge
      omega
    have hle_r : (100 : ℝ) * |(h : ℝ)| ≤ (d : ℝ) := by exact_mod_cast hle_d
    linarith
  · have hcube := C.sum_inv_cube_D_le hx04
    have hH1_r : |(h : ℝ)| ^ 3 ≤ (C.H1 : ℝ) ^ 3 := by
      have hh_r : |(h : ℝ)| ≤ (C.H1 : ℝ) := by exact_mod_cast hh_le
      exact pow_le_pow_left₀ (abs_nonneg _) hh_r 3
    have hH1_bound : (C.H1 : ℝ) ^ 3 * (C.r8 : ℝ) ≤ (C.x0 : ℝ) ^ (3 * C.e - 1) := by
      exact_mod_cast C.H1_cube_mul_r8_le
    have hr8_r : (12000 : ℝ) < (C.r8 : ℝ) := by exact_mod_cast hr8
    have h12 : 1000 * (C.H1 : ℝ) ^ 3 * (12 / (C.x0 : ℝ) ^ (3 * C.e - 1)) < 1 := by
      have hden_pos : (0 : ℝ) < (C.x0 : ℝ) ^ (3 * C.e - 1) := by positivity
      have h1 : 1000 * (C.H1 : ℝ) ^ 3 * (12 / (C.x0 : ℝ) ^ (3 * C.e - 1)) =
          12000 * (C.H1 : ℝ) ^ 3 / (C.x0 : ℝ) ^ (3 * C.e - 1) := by ring
      rw [h1, div_lt_one hden_pos]
      have hH1_nn : (0 : ℝ) ≤ (C.H1 : ℝ) ^ 3 := by positivity
      rcases eq_or_lt_of_le hH1_nn with h0 | hpos
      · rw [← h0]; simp [hden_pos]
      · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hr8_r hpos) (by linarith)
    have hsum_nn : 0 ≤ ∑ d ∈ C.D, (1 : ℝ) / (d : ℝ) ^ 3 := Finset.sum_nonneg fun _ _ => by positivity
    have hstep1 : 1000 * |(h : ℝ)| ^ 3 * ∑ d ∈ C.D, (1 : ℝ) / (d : ℝ) ^ 3 ≤
        1000 * (C.H1 : ℝ) ^ 3 * (12 / (C.x0 : ℝ) ^ (3 * C.e - 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hH1_r (by norm_num)) hcube hsum_nn (by positivity)
    linarith [Real.pi_gt_three]

/-! ### Range 2: Small intermediate `H1 < |h|` and `2 * |h| < y0` -/

lemma four_mul_H1_sq_ge (hx0 : 4 ≤ C.x0) :
    C.x0 ^ (2 * C.e - 1) * C.r8 ^ 2 ≤ 4 * C.H1 ^ 2 := by
  have hr2_ge : C.x0 ≤ 4 * C.r2 ^ 2 := by
    have hlt : C.x0 < (C.r2 + 1) ^ 2 := by unfold r2; simpa [sq] using Nat.lt_succ_sqrt C.x0
    have hr2_pos : 1 ≤ C.r2 := Nat.le_sqrt.mpr (by omega)
    have hsq : (C.r2 + 1) ^ 2 ≤ 4 * C.r2 ^ 2 := by nlinarith
    omega
  have hexp : 2 * (C.e - 1) + 1 = 2 * C.e - 1 := by have := C.he; omega
  calc C.x0 ^ (2 * C.e - 1) * C.r8 ^ 2
      = C.x0 ^ (2 * (C.e - 1)) * C.x0 * C.r8 ^ 2 := by rw [← pow_succ, hexp]
    _ ≤ C.x0 ^ (2 * (C.e - 1)) * (4 * C.r2 ^ 2) * C.r8 ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr2_ge)
    _ = 4 * C.H1 ^ 2 := by unfold H1; ring

theorem range2_norm_le (hx0 : 4 ≤ C.x0) {h : ℤ}
    (hh_lo : (C.H1 : ℤ) < |h|) (hh_hi : 2 * |h| < (C.y0 : ℤ)) :
    ‖fTerm C.D C.α h‖ ≤
      Real.exp (-(C.cAlpha * ((C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ))))) := by
  have hx02 : 2 ≤ C.x0 := by omega
  have hlog_pos : 0 < Real.log (C.x0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.x0))
  refine le_trans (norm_fTerm_le_exp C.D C.hα h (fun d hd => C.D_pos hx02 hd)) ?_
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_le_neg_iff]
  change C.cAlpha * _ ≤ C.cAlpha * _
  refine mul_le_mul_of_nonneg_left ?_ C.cAlpha_pos.le
  -- `Q i0 ⊆ D`
  have hQ0_sub : C.Q C.i0 ⊆ C.D := by
    intro q hq
    have h1 := C.mul_prod_mem_D hx02 C.h1_mem_B
      (S := {q}) (by intro r hr; rw [Finset.mem_singleton.mp hr]; exact Finset.mem_biUnion.mpr ⟨C.i0, Finset.mem_univ _, hq⟩)
      (Finset.singleton_nonempty q)
    simpa using h1
  have hsub_sum : ∑ q ∈ C.Q C.i0, ((centRem h q : ℝ) / (q : ℝ)) ^ 2 ≤
      ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hQ0_sub (fun _ _ _ => by positivity)
  have hterm : ∀ q ∈ C.Q C.i0,
      ((C.H1 : ℝ) / ((2 * C.x0 : ℝ) ^ C.e)) ^ 2 ≤ ((centRem h q : ℝ) / (q : ℝ)) ^ 2 := by
    intro q hq
    have hq_mem := C.hQ_mem C.i0 q hq
    have hq_pos : 0 < q := lt_of_lt_of_le (by have := C.y_ge_four hx02 C.i0; unfold y at this; omega) hq_mem.1
    have h2h_lt : 2 * |h| < (q : ℤ) := lt_of_lt_of_le hh_hi (by exact_mod_cast hq_mem.1)
    rw [centRem_eq_self_of_abs_le hq_pos h2h_lt]
    have hH1_le : (C.H1 : ℝ) ≤ |(h : ℝ)| := by exact_mod_cast hh_lo.le
    have hq_le : (q : ℝ) ≤ (2 * (C.x0 : ℝ)) ^ C.e := by exact_mod_cast hq_mem.2.le
    have hfrac : (C.H1 : ℝ) / (2 * (C.x0 : ℝ)) ^ C.e ≤ |(h : ℝ)| / (q : ℝ) :=
      div_le_div₀ (abs_nonneg _) hH1_le (Nat.cast_pos.mpr hq_pos) hq_le
    have hsq := pow_le_pow_left₀ (by positivity) hfrac 2
    conv_rhs at hsq => rw [div_pow, sq_abs, ← div_pow]
    exact hsq
  have hQ0_lb := C.hQ_card_lb C.i0
  change (C.x0 : ℝ) / (10 * Real.log (C.x0 : ℝ)) ≤ ((C.Q C.i0).card : ℝ) at hQ0_lb
  have hH1_sq : (C.x0 : ℝ) ^ (2 * C.e - 1) * (C.r8 : ℝ) ^ 2 ≤ 4 * (C.H1 : ℝ) ^ 2 := by
    exact_mod_cast C.four_mul_H1_sq_ge hx0
  have hx0_pos : (0 : ℝ) < (C.x0 : ℝ) := by positivity
  calc (C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ))
      = ((C.x0 : ℝ) / (10 * Real.log (C.x0 : ℝ))) *
          ((C.x0 : ℝ) ^ (2 * C.e - 1) * (C.r8 : ℝ) ^ 2 / (4 * ((2 * (C.x0 : ℝ)) ^ C.e) ^ 2)) := by
        have hpow : ((2 * (C.x0 : ℝ)) ^ C.e) ^ 2 = (4 : ℝ) ^ C.e * (C.x0 : ℝ) * (C.x0 : ℝ) ^ (2 * C.e - 1) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          have h22 : ((2 : ℝ) ^ (C.e * 2)) = (4 : ℝ) ^ C.e := by
            rw [mul_comm, pow_mul]; norm_num
          rw [h22, mul_assoc, ← _root_.pow_succ']
          congr 2; have := C.he; omega
        rw [hpow]; field_simp [hlog_pos.ne', hx0_pos.ne']; ring
    _ ≤ ((C.Q C.i0).card : ℝ) * (((C.H1 : ℝ) / (2 * (C.x0 : ℝ)) ^ C.e) ^ 2) := by
        refine mul_le_mul hQ0_lb ?_ (by positivity) (Nat.cast_nonneg _)
        rw [div_pow]
        have hden_pos : (0 : ℝ) < ((2 * (C.x0 : ℝ)) ^ C.e) ^ 2 := by positivity
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith [hH1_sq]
    _ = ∑ _q ∈ C.Q C.i0, ((C.H1 : ℝ) / (2 * (C.x0 : ℝ)) ^ C.e) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ C.Q C.i0, ((centRem h q : ℝ) / (q : ℝ)) ^ 2 := Finset.sum_le_sum hterm
    _ ≤ ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := hsub_sum

/-! ### Range 4: Large `|h|` pigeonhole and `b₀ ∤ M` top-band closure -/

/-- Sub-step 4a + 4b + 4c: for any `i : Fin s` and any `h : ℤ`,
either `‖fTerm D α h‖ ≤ exp(-(y i)^5)` or `h` is within `(y i)^(t - 2)` of a multiple of `R i`. -/
theorem range4_step (hx0 : 4 ≤ C.x0) (i : Fin C.s) (h : ℤ)
    (hcard_ge : 24 * C.t ≤ (C.Q i).card)
    (hdecay_a : (C.y i : ℝ) ^ 5 ≤
      C.cAlpha * ((((C.Q i).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ) / 2) /
        (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4))
    (hdecay_c : (C.y i : ℝ) ^ 5 ≤
      C.cAlpha * ((((C.Q i).card : ℝ) / 8) ^ (C.t - 1) / ((C.t - 1).factorial : ℝ)) *
        (9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y i : ℝ) ^ 2))) :
    ‖fTerm C.D C.α h‖ ≤ Real.exp (-((C.y i : ℝ) ^ 5)) ∨
      ∃ M : ℤ, (C.R i : ℤ) ∣ M ∧ |h - M| ≤ (C.y i : ℤ) ^ (C.t - 2) := by
  have hx02 : 2 ≤ C.x0 := by omega
  have ht2 : 2 ≤ C.t := by unfold t; have := C.he; omega
  have hy4 : 4 ≤ C.y i := C.y_ge_four hx02 i
  have hQi_sub : C.Q i ⊆ C.QAll := fun q hq => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩
  let S := (C.Q i).powersetCard C.t
  let Bad := S.filter (fun T => (C.y i : ℤ) ^ (C.t - 2) < |centRem h (∏ q ∈ T, q)|)
  by_cases hbad_ge : S.card ≤ 2 * Bad.card
  · -- Sub-step 4a: at least half of `t`-subsets of `Q i` are bad!
    left
    refine le_trans (norm_fTerm_le_exp C.D C.hα h (fun d hd => C.D_pos hx02 hd)) ?_
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_le_neg_iff]
    change (C.y i : ℝ) ^ 5 ≤ C.cAlpha * ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2
    -- Map `T ∈ Bad` injectively into `D` via `T ↦ ∏ q ∈ T, q`
    have hBad_img_sub : Bad.image (fun T => ∏ q ∈ T, q) ⊆ C.D := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
      have hTS := (Finset.mem_filter.mp hT).1
      have ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hTS
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hmem := C.mul_prod_mem_D hx02 C.h1_mem_B (Finset.Subset.trans hTsub hQi_sub) hTne
      simpa using hmem
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ q ∈ T, q) (Bad : Set (Finset ℕ)) := by
      refine Set.InjOn.mono ?_ (prod_coprime_inj (fun q hq => C.QAll_gt_one hx02 hq)
        (fun q1 hq1 q2 hq2 hne => C.QAll_coprime hq1 hq2 hne))
      intro T hT
      have hTsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
      exact Finset.mem_powerset.mpr (Finset.Subset.trans hTsub hQi_sub)
    have hsum1 : ∑ T ∈ Bad, ((centRem h (∏ q ∈ T, q) : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)) ^ 2 ≤
        ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
      rw [← Finset.sum_image (f := fun d => ((centRem h d : ℝ) / (d : ℝ)) ^ 2) (fun a ha b hb h => hinj ha hb h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hBad_img_sub (fun _ _ _ => by positivity)
    have hterm : ∀ T ∈ Bad,
        (1 : ℝ) / (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4) ≤
          ((centRem h (∏ q ∈ T, q) : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)) ^ 2 := by
      intro T hT
      have ⟨hTS, hTgt⟩ := Finset.mem_filter.mp hT
      have ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hTS
      have hP_pos : 0 < ∏ q ∈ T, q := Finset.prod_pos fun q hq =>
        lt_trans Nat.zero_lt_one (C.QAll_gt_one hx02 (hQi_sub (hTsub hq)))
      have hP_le : ∏ q ∈ T, q ≤ (2 ^ C.e * C.y i) ^ C.t := by
        calc ∏ q ∈ T, q ≤ ∏ _q ∈ T, (2 ^ C.e * C.y i) :=
              Finset.prod_le_prod fun q hq => by
                have hlt := (C.hQ_mem i q (hTsub hq)).2
                rw [mul_pow] at hlt; unfold y; exact hlt.le
          _ = (2 ^ C.e * C.y i) ^ C.t := by rw [Finset.prod_const, hTcard]
      have hP_le_r : ((∏ q ∈ T, q : ℕ) : ℝ) ≤ ((2 : ℝ) ^ C.e) ^ C.t * (C.y i : ℝ) ^ C.t := by
        calc ((∏ q ∈ T, q : ℕ) : ℝ)
            ≤ (((2 ^ C.e * C.y i) ^ C.t : ℕ) : ℝ) := by exact_mod_cast hP_le
          _ = ((2 : ℝ) ^ C.e) ^ C.t * (C.y i : ℝ) ^ C.t := by push_cast; rw [mul_pow]
      have hnum_ge : (C.y i : ℝ) ^ (C.t - 2) ≤ |(centRem h (∏ q ∈ T, q) : ℝ)| := by
        exact_mod_cast hTgt.le
      have hfrac : (C.y i : ℝ) ^ (C.t - 2) / (((2 : ℝ) ^ C.e) ^ C.t * (C.y i : ℝ) ^ C.t) ≤
          |(centRem h (∏ q ∈ T, q) : ℝ)| / ((∏ q ∈ T, q : ℕ) : ℝ) :=
        div_le_div₀ (abs_nonneg _) hnum_ge (Nat.cast_pos.mpr hP_pos) hP_le_r
      have hsimp : (C.y i : ℝ) ^ (C.t - 2) / (((2 : ℝ) ^ C.e) ^ C.t * (C.y i : ℝ) ^ C.t) =
          1 / (((2 : ℝ) ^ C.e) ^ C.t * (C.y i : ℝ) ^ 2) := by
        have hy_pos : (0 : ℝ) < (C.y i : ℝ) := by positivity
        have h2_ne : (((2 : ℝ) ^ C.e) ^ C.t) ≠ 0 := by positivity
        have hrew : (C.y i : ℝ) ^ C.t = (C.y i : ℝ) ^ (C.t - 2) * (C.y i : ℝ) ^ 2 := by
          rw [← pow_add, show C.t - 2 + 2 = C.t by omega]
        rw [hrew]
        field_simp [hy_pos.ne', h2_ne]
      rw [hsimp] at hfrac
      have hsq := pow_le_pow_left₀ (by positivity) hfrac 2
      conv_rhs at hsq => rw [div_pow, sq_abs, ← div_pow]
      have hsq_eq : (1 / (((2 : ℝ) ^ C.e) ^ C.t * (C.y i : ℝ) ^ 2)) ^ 2 =
          1 / (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4) := by
        rw [one_div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm C.t 2]
        ring
      rwa [hsq_eq] at hsq
    have hBad_lb : (((C.Q i).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ) / 2 ≤ (Bad.card : ℝ) := by
      have hS_lb := card_powersetCard_ge (C.Q i) C.t (by omega)
      have hbad_r : (S.card : ℝ) ≤ 2 * (Bad.card : ℝ) := by exact_mod_cast hbad_ge
      linarith
    have hsum_lb : ((((C.Q i).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ) / 2) /
        (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4) ≤
        ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
      calc ((((C.Q i).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ) / 2) /
              (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4)
          = ((((C.Q i).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ) / 2) *
              (1 / (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4)) := by ring
        _ ≤ (Bad.card : ℝ) * (1 / (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_right hBad_lb (by positivity)
        _ = ∑ _T ∈ Bad, (1 : ℝ) / (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ Bad, ((centRem h (∏ q ∈ T, q) : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)) ^ 2 :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := hsum1
    have hmul := mul_le_mul_of_nonneg_left hsum_lb C.cAlpha_pos.le
    rw [mul_div_assoc] at hdecay_a
    linarith
  · -- Sub-step 4b: fewer than half are bad ⇒ apply `exists_common_multiple_of_good`!
    push Not at hbad_ge
    obtain ⟨G0, M, hG0_sub, hG0_card, hM_close, hG0_dvd⟩ :=
      exists_common_multiple_of_good ht2 (by omega : 2 < C.y i)
        (fun q hq => (C.hQ_mem i q hq).1) (by omega) hbad_ge
    -- Sub-step 4c: check if every `q* ∈ QLe i` divides `M`
    by_cases hall : ∀ q ∈ C.QLe i, (q : ℤ) ∣ M
    · right
      refine ⟨M, ?_, hM_close⟩
      -- Since elements of `QLe i` are pairwise coprime, `∏ q ∈ QLe i, q ∣ M`!
      have hQLe_sub : C.QLe i ⊆ C.QAll := by
        intro q hq
        rw [QLe, Finset.mem_biUnion] at hq
        rcases hq with ⟨j, _, hqj⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hqj⟩
      have hdvd_nat : C.R i ∣ M.natAbs := by
        unfold R
        exact prod_dvd_of_nat_coprime
          (fun q1 hq1 q2 hq2 hne => C.QAll_coprime (hQLe_sub hq1) (hQLe_sub hq2) hne)
          (fun q hq => Int.natCast_dvd.mp (hall q hq))
      exact Int.natCast_dvd.mpr hdvd_nat
    · -- Some `q* ∈ QLe i` does NOT divide `M`!
      left
      push Not at hall
      obtain ⟨qs, hqs_mem, hqs_ndvd⟩ := hall
      have hqs_QAll : qs ∈ C.QAll := by
        rw [QLe, Finset.mem_biUnion] at hqs_mem
        rcases hqs_mem with ⟨j, _, hqj⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hqj⟩
      have hqs_le : qs ≤ 2 ^ C.e * C.y i := by
        rw [QLe, Finset.mem_biUnion] at hqs_mem
        rcases hqs_mem with ⟨j, hj, hqj⟩
        have hji : j.1 ≤ i.1 := (Finset.mem_filter.mp hj).2
        have hlt := (C.hQ_mem j qs hqj).2
        rw [mul_pow] at hlt
        exact le_trans hlt.le (Nat.mul_le_mul_left _ (C.y_mono hji))
      have hqs_ge2 : 2 ≤ qs := by have := C.QAll_gt_one hx02 hqs_QAll; omega
      let G1 := G0.erase qs
      let Uset := G1.powersetCard (C.t - 1)
      have hG1_card : (C.Q i).card ≤ 4 * G1.card := by
        have : G0.card - 1 ≤ G1.card := by
          dsimp only [G1]
          by_cases hmem : qs ∈ G0
          · rw [Finset.card_erase_of_mem hmem]
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        omega
      have hG1_ge_2t : 2 * (C.t - 1) ≤ G1.card := by omega
      -- Map `U ∈ Uset` injectively into `D` via `U ↦ qs * ∏ q ∈ U, q`
      have hU_img_sub : Uset.image (fun U => qs * ∏ q ∈ U, q) ⊆ C.D := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨U, hU, rfl⟩
        have ⟨hUsub, _⟩ := Finset.mem_powersetCard.mp hU
        have hqs_notU : qs ∉ U := fun h => (Finset.mem_erase.mp (hUsub h)).1 rfl
        have hprod : ∏ q ∈ insert qs U, q = qs * ∏ q ∈ U, q := Finset.prod_insert hqs_notU
        rw [← hprod]
        have hins_sub : insert qs U ⊆ C.QAll := by
          intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hrU
          · exact hqs_QAll
          · exact hQi_sub (hG0_sub (Finset.mem_erase.mp (hUsub hrU)).2)
        simpa using C.mul_prod_mem_D hx02 C.h1_mem_B hins_sub (Finset.insert_nonempty _ _)
      have hU_inj : Set.InjOn (fun U : Finset ℕ => qs * ∏ q ∈ U, q) (Uset : Set (Finset ℕ)) := by
        intro U1 hU1 U2 hU2 heq
        have hP : ∏ q ∈ U1, q = ∏ q ∈ U2, q := Nat.eq_of_mul_eq_mul_left (by omega) heq
        refine prod_coprime_inj (fun q hq => C.QAll_gt_one hx02 hq)
          (fun q1 hq1 q2 hq2 hne => C.QAll_coprime hq1 hq2 hne) ?_ ?_ hP
        · have hsub := (Finset.mem_powersetCard.mp hU1).1
          exact Finset.mem_powerset.mpr fun r hr => hQi_sub (hG0_sub (Finset.mem_erase.mp (hsub hr)).2)
        · have hsub := (Finset.mem_powersetCard.mp hU2).1
          exact Finset.mem_powerset.mpr fun r hr => hQi_sub (hG0_sub (Finset.mem_erase.mp (hsub hr)).2)
      refine le_trans (norm_fTerm_le_exp C.D C.hα h (fun d hd => C.D_pos hx02 hd)) ?_
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_le_neg_iff]
      change (C.y i : ℝ) ^ 5 ≤ C.cAlpha * ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2
      have hsum1 : ∑ U ∈ Uset, ((centRem h (qs * ∏ q ∈ U, q) : ℝ) / ((qs * ∏ q ∈ U, q : ℕ) : ℝ)) ^ 2 ≤
          ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
        rw [← Finset.sum_image (f := fun d => ((centRem h d : ℝ) / (d : ℝ)) ^ 2) (fun a ha b hb h => hU_inj ha hb h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hU_img_sub (fun _ _ _ => by positivity)
      have hterm : ∀ U ∈ Uset,
          9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y i : ℝ) ^ 2) ≤
            ((centRem h (qs * ∏ q ∈ U, q) : ℝ) / ((qs * ∏ q ∈ U, q : ℕ) : ℝ)) ^ 2 := by
        intro U hU
        have ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
        let u := ∏ q ∈ U, q
        have hu_ge : (C.y i) ^ (C.t - 1) ≤ u := by
          calc (C.y i) ^ (C.t - 1) = ∏ _q ∈ U, C.y i := by rw [Finset.prod_const, hUcard]
            _ ≤ ∏ q ∈ U, q := Finset.prod_le_prod fun q hq =>
                (C.hQ_mem i q (hG0_sub (Finset.mem_erase.mp (hUsub hq)).2)).1
        have hu_pos : 0 < u := lt_of_lt_of_le (pow_pos (by omega) _) hu_ge
        have hu_dvd_M : (u : ℤ) ∣ M := by
          have hdvd_nat : u ∣ M.natAbs :=
            prod_dvd_of_nat_coprime
              (fun q1 hq1 q2 hq2 hne => C.QAll_coprime
                (hQi_sub (hG0_sub (Finset.mem_erase.mp (hUsub hq1)).2))
                (hQi_sub (hG0_sub (Finset.mem_erase.mp (hUsub hq2)).2)) hne)
              (fun q hq => Int.natCast_dvd.mp (hG0_dvd q (Finset.mem_erase.mp (hUsub hq)).2))
          exact Int.natCast_dvd.mpr hdvd_nat
        have hclose : 4 * |h - M| ≤ (u : ℤ) := by
          have h4y : 4 * (C.y i) ^ (C.t - 2) ≤ (C.y i) ^ (C.t - 1) := by
            have hts : C.t - 1 = (C.t - 2) + 1 := by omega
            calc 4 * (C.y i) ^ (C.t - 2) ≤ (C.y i) * (C.y i) ^ (C.t - 2) := Nat.mul_le_mul_right _ hy4
              _ = (C.y i) ^ (C.t - 1) := by rw [← _root_.pow_succ', ← hts]
          have h4y_z : 4 * (C.y i : ℤ) ^ (C.t - 2) ≤ (u : ℤ) := by
            exact_mod_cast le_trans h4y hu_ge
          omega
        have hpert := centRem_perturb_lb hqs_ge2 hu_pos hu_dvd_M hqs_ndvd hclose
        have hpert_r : 3 * (u : ℝ) ≤ 4 * |(centRem h (qs * u) : ℝ)| := by exact_mod_cast hpert
        have hqs_r : (qs : ℝ) ≤ (2 : ℝ) ^ C.e * (C.y i : ℝ) := by exact_mod_cast hqs_le
        have hu_pos_r : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
        have hqs_pos_r : (0 : ℝ) < (qs : ℝ) := by positivity
        have hfrac : 3 / (4 * ((2 : ℝ) ^ C.e * (C.y i : ℝ))) ≤
            |(centRem h (qs * u) : ℝ)| / ((qs * u : ℕ) : ℝ) := by
          rw [Nat.cast_mul]
          calc 3 / (4 * ((2 : ℝ) ^ C.e * (C.y i : ℝ)))
              ≤ 3 / (4 * (qs : ℝ)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (mul_le_mul_of_nonneg_left hqs_r (by norm_num))
            _ = (3 * (u : ℝ)) / (4 * ((qs : ℝ) * (u : ℝ))) := by field_simp [hqs_pos_r.ne', hu_pos_r.ne']
            _ ≤ (4 * |(centRem h (qs * u) : ℝ)|) / (4 * ((qs : ℝ) * (u : ℝ))) :=
                div_le_div_of_nonneg_right hpert_r (by positivity)
            _ = |(centRem h (qs * u) : ℝ)| / ((qs : ℝ) * (u : ℝ)) := by field_simp
        have hsq := pow_le_pow_left₀ (by positivity) hfrac 2
        conv_rhs at hsq => rw [div_pow, sq_abs, ← div_pow]
        have hsq_eq : (3 / (4 * ((2 : ℝ) ^ C.e * (C.y i : ℝ)))) ^ 2 =
            9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y i : ℝ) ^ 2) := by ring
        rwa [hsq_eq] at hsq
      have hU_card_lb : (((C.Q i).card : ℝ) / 8) ^ (C.t - 1) / ((C.t - 1).factorial : ℝ) ≤
          (Uset.card : ℝ) := by
        have h1 := card_powersetCard_ge G1 (C.t - 1) hG1_ge_2t
        have hG1_r : ((C.Q i).card : ℝ) / 8 ≤ (G1.card : ℝ) / 2 := by
          have : ((C.Q i).card : ℝ) ≤ 4 * (G1.card : ℝ) := by exact_mod_cast hG1_card
          linarith
        have hpow := pow_le_pow_left₀ (by positivity) hG1_r (C.t - 1)
        exact le_trans (div_le_div_of_nonneg_right hpow (by positivity)) h1
      have hsum_lb : ((((C.Q i).card : ℝ) / 8) ^ (C.t - 1) / ((C.t - 1).factorial : ℝ)) *
          (9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y i : ℝ) ^ 2)) ≤
          ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
        calc _ ≤ (Uset.card : ℝ) * (9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y i : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right hU_card_lb (by positivity)
          _ = ∑ _U ∈ Uset, (9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y i : ℝ) ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ U ∈ Uset, ((centRem h (qs * ∏ q ∈ U, q) : ℝ) / ((qs * ∏ q ∈ U, q : ℕ) : ℝ)) ^ 2 :=
                Finset.sum_le_sum hterm
          _ ≤ ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := hsum1
      have hmul := mul_le_mul_of_nonneg_left hsum_lb C.cAlpha_pos.le
      rw [mul_assoc] at hdecay_c
      linarith

/-- For `(y i)^(t - 2) < |h|` and `3 * |h| ≤ R i`, `‖fTerm D α h‖ ≤ exp(-(y i)^5)`. -/
theorem range4_mid_norm_le (hx0 : 4 ≤ C.x0) (i : Fin C.s) {h : ℤ}
    (hcard_ge : 24 * C.t ≤ (C.Q i).card)
    (hdecay_a : (C.y i : ℝ) ^ 5 ≤
      C.cAlpha * ((((C.Q i).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ) / 2) /
        (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4))
    (hdecay_c : (C.y i : ℝ) ^ 5 ≤
      C.cAlpha * ((((C.Q i).card : ℝ) / 8) ^ (C.t - 1) / ((C.t - 1).factorial : ℝ)) *
        (9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y i : ℝ) ^ 2)))
    (hh_lo : (C.y i : ℤ) ^ (C.t - 2) < |h|)
    (hh_hi : 3 * |h| ≤ (C.R i : ℤ)) :
    ‖fTerm C.D C.α h‖ ≤ Real.exp (-((C.y i : ℝ) ^ 5)) := by
  have hx02 : 2 ≤ C.x0 := by omega
  rcases C.range4_step hx0 i h hcard_ge hdecay_a hdecay_c with hle | ⟨M, hRM, hM_close⟩
  · exact hle
  · exfalso
    rcases eq_or_ne M 0 with rfl | hM0
    · simp only [sub_zero] at hM_close; omega
    · have hR_le_M : (C.R i : ℤ) ≤ |M| := by
        rcases hRM with ⟨k, rfl⟩
        have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hM0
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        have : 1 ≤ |k| := Int.one_le_abs hk0
        nlinarith
      -- Also `3 * (y i)^(t - 2) < R i` because `R i ≥ (y i)^(|Q i|) ≥ (y i)^(24 t)`!
      have hR_big : 3 * (C.y i) ^ (C.t - 2) < C.R i := by
        have hQi_sub : C.Q i ⊆ C.QLe i := fun q hq =>
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hq⟩
        have hQLe_sub : C.QLe i ⊆ C.QAll := by
          intro q hq; rw [QLe, Finset.mem_biUnion] at hq
          rcases hq with ⟨j, _, hqj⟩; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hqj⟩
        have hR_ge1 : ∏ q ∈ C.Q i, q ≤ C.R i :=
          Finset.prod_le_prod_of_subset_of_one_le hQi_sub fun q hq _ =>
            (C.QAll_gt_one hx02 (hQLe_sub hq)).le
        have hR_ge2 : (C.y i) ^ (C.Q i).card ≤ ∏ q ∈ C.Q i, q := by
          calc (C.y i) ^ (C.Q i).card = ∏ _q ∈ C.Q i, C.y i := (Finset.prod_const _).symm
            _ ≤ ∏ q ∈ C.Q i, q := Finset.prod_le_prod fun q hq => (C.hQ_mem i q hq).1
        have hy4 : 4 ≤ C.y i := C.y_ge_four hx02 i
        have ht2 : 2 ≤ C.t := by unfold t; have := C.he; omega
        have hexp : C.t - 2 + 1 ≤ (C.Q i).card := by omega
        calc 3 * (C.y i) ^ (C.t - 2) < C.y i * (C.y i) ^ (C.t - 2) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
          _ = (C.y i) ^ (C.t - 2 + 1) := by rw [← _root_.pow_succ']
          _ ≤ (C.y i) ^ (C.Q i).card := Nat.pow_le_pow_right (by omega) hexp
          _ ≤ C.R i := le_trans hR_ge2 hR_ge1
      have hR_big_z : 3 * (C.y i : ℤ) ^ (C.t - 2) < (C.R i : ℤ) := by exact_mod_cast hR_big
      have htri : |M| - |h - M| ≤ |h| := by
        have : |M| ≤ |h| + |h - M| := by
          have hMeq : M = h + -(h - M) := by ring
          conv_lhs => rw [hMeq]
          exact le_trans (abs_add_le _ _) (by rw [abs_neg])
        omega
      omega

/-- Top-band closure (`R last / 3 < |h| ≤ m / 2`) via `b₀ ∤ M`! -/
theorem range4_top_norm_le (hx0 : 4 ≤ C.x0) {h : ℤ}
    (hcard_ge : 24 * C.t ≤ (C.Q C.iLast).card)
    (hdecay_a : (C.y C.iLast : ℝ) ^ 5 ≤
      C.cAlpha * ((((C.Q C.iLast).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ) / 2) /
        (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y C.iLast : ℝ) ^ 4))
    (hdecay_c : (C.y C.iLast : ℝ) ^ 5 ≤
      C.cAlpha * ((((C.Q C.iLast).card : ℝ) / 8) ^ (C.t - 1) / ((C.t - 1).factorial : ℝ)) *
        (9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y C.iLast : ℝ) ^ 2)))
    (hdecay_top : (C.y C.iLast : ℝ) ^ 5 ≤
      C.cAlpha * ((((C.Q C.iLast).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ)) *
        (9 / (16 * (4 * (C.y C.iLast : ℝ)) ^ 2)))
    (hh_lo : (C.R C.iLast : ℤ) < 3 * |h|)
    (hh_hi : 2 * |h| ≤ (C.m : ℤ)) :
    ‖fTerm C.D C.α h‖ ≤ Real.exp (-((C.y C.iLast : ℝ) ^ 5)) := by
  have hx02 : 2 ≤ C.x0 := by omega
  have hy4 : 4 ≤ C.y C.iLast := C.y_ge_four hx02 C.iLast
  rcases C.range4_step hx0 C.iLast h hcard_ge hdecay_a hdecay_c with hle | ⟨M, hRM, hM_close⟩
  · exact hle
  · -- Show `0 < |M| < m`, hence `∃ b0 ∈ B, ¬ ((b0 : ℤ) ∣ M)`!
    have hR_big : 4 * (C.y C.iLast) ^ (C.t - 2) < C.R C.iLast := by
      have hQi_sub : C.Q C.iLast ⊆ C.QLe C.iLast := fun q hq =>
        Finset.mem_biUnion.mpr ⟨C.iLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hq⟩
      have hQLe_sub : C.QLe C.iLast ⊆ C.QAll := by
        intro q hq; rw [QLe, Finset.mem_biUnion] at hq
        rcases hq with ⟨j, _, hqj⟩; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hqj⟩
      have hR_ge1 : ∏ q ∈ C.Q C.iLast, q ≤ C.R C.iLast :=
        Finset.prod_le_prod_of_subset_of_one_le hQi_sub fun q hq _ =>
          (C.QAll_gt_one hx02 (hQLe_sub hq)).le
      have hR_ge2 : (C.y C.iLast) ^ (C.Q C.iLast).card ≤ ∏ q ∈ C.Q C.iLast, q := by
        calc (C.y C.iLast) ^ (C.Q C.iLast).card = ∏ _q ∈ C.Q C.iLast, C.y C.iLast := (Finset.prod_const _).symm
          _ ≤ ∏ q ∈ C.Q C.iLast, q := Finset.prod_le_prod fun q hq => (C.hQ_mem C.iLast q hq).1
      have ht2 : 2 ≤ C.t := by unfold t; have := C.he; omega
      have hexp : C.t - 2 + 2 ≤ (C.Q C.iLast).card := by omega
      calc 4 * (C.y C.iLast) ^ (C.t - 2) < (C.y C.iLast) ^ 2 * (C.y C.iLast) ^ (C.t - 2) :=
            Nat.mul_lt_mul_of_pos_right (by nlinarith) (pow_pos (by omega) _)
        _ = (C.y C.iLast) ^ (C.t - 2 + 2) := by rw [pow_add, mul_comm]
        _ ≤ (C.y C.iLast) ^ (C.Q C.iLast).card := Nat.pow_le_pow_right (by omega) hexp
        _ ≤ C.R C.iLast := le_trans hR_ge2 hR_ge1
    have hR_dvd_m : C.R C.iLast ∣ C.m := by
      -- `QLe iLast = QAll`, and `1 * ∏ q ∈ QAll, q ∈ D` (since `QAll` is nonempty)
      have hQne : (C.QLe C.iLast).Nonempty := by
        have hqpos : 0 < (C.Q C.iLast).card := by unfold t at hcard_ge; have := C.he; omega
        obtain ⟨q, hq⟩ := Finset.card_pos.mp hqpos
        exact ⟨q, Finset.mem_biUnion.mpr ⟨C.iLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hq⟩⟩
      have hQLe_sub : C.QLe C.iLast ⊆ C.QAll := by
        intro q hq
        rw [QLe, Finset.mem_biUnion] at hq
        rcases hq with ⟨j, _, hqj⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hqj⟩
      have hmemD : C.R C.iLast ∈ C.D := by
        simpa [R] using C.mul_prod_mem_D hx02 C.h1_mem_B hQLe_sub hQne
      exact C.D_dvd_m hmemD
    have hR_le_m : C.R C.iLast ≤ C.m := Nat.le_of_dvd C.hm_pos hR_dvd_m
    have hM_ne : M ≠ 0 := by
      intro h0; subst h0; simp only [sub_zero] at hM_close
      have : 4 * (C.y C.iLast : ℤ) ^ (C.t - 2) < (C.R C.iLast : ℤ) := by exact_mod_cast hR_big
      omega
    have hM_lt_m : |M| < (C.m : ℤ) := by
      have htri : |M| ≤ |h| + |h - M| := by
        have hMeq : M = h + -(h - M) := by ring
        conv_lhs => rw [hMeq]
        exact le_trans (abs_add_le _ _) (by rw [abs_neg])
      have h1 : 4 * (C.y C.iLast : ℤ) ^ (C.t - 2) < (C.m : ℤ) := by
        exact_mod_cast lt_of_lt_of_le hR_big hR_le_m
      omega
    have hm_ndvd : ¬ ((C.m : ℤ) ∣ M) := by
      intro hdvd
      rcases hdvd with ⟨k, rfl⟩
      have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hM_ne
      rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr C.hm_pos)] at hM_lt_m
      have : 1 ≤ |k| := Int.one_le_abs hk0
      nlinarith
    have hex_d0 : ∃ d0 ∈ C.D, ¬ ((d0 : ℤ) ∣ M) := by
      by_contra hall
      push Not at hall
      have hnat : ∀ d ∈ C.D, d ∣ M.natAbs := fun d hd => Int.natCast_dvd.mp (hall d hd)
      exact hm_ndvd (Int.natCast_dvd.mpr ((C.hm_eq_lcm M.natAbs).mp hnat))
    obtain ⟨d0, hd0, hd0_ndvd⟩ := hex_d0
    rcases (C.hD_eq d0).mp hd0 with ⟨_, b0, hb0, S0, hS0, rfl⟩
    have hQAll_eq : C.QAll = C.QLe C.iLast := by
      ext q; simp only [QAll, QLe, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨j, hqj⟩ => ⟨j, Nat.le_sub_one_of_lt j.2, hqj⟩, fun ⟨j, _, hqj⟩ => ⟨j, hqj⟩⟩
    have hS0_dvd_M : ((∏ q ∈ S0, q : ℕ) : ℤ) ∣ M := by
      have h1 : (∏ q ∈ S0, q) ∣ C.R C.iLast :=
        Finset.prod_dvd_prod_of_subset _ _ id (hQAll_eq ▸ hS0)
      exact dvd_trans (Int.natCast_dvd_natCast.mpr h1) hRM
    have hb0_ndvd : ¬ ((b0 : ℤ) ∣ M) := by
      intro hb0_dvd
      have hcop : Nat.Coprime b0 (∏ q ∈ S0, q) :=
        Nat.Coprime.prod_right fun q hq => C.B_coprime_QAll hb0 (hS0 hq)
      have hmul_dvd : b0 * ∏ q ∈ S0, q ∣ M.natAbs :=
        hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hb0_dvd) (Int.natCast_dvd.mp hS0_dvd_M)
      exact hd0_ndvd (Int.natCast_dvd.mpr hmul_dvd)
    have hb0_ge2 : 2 ≤ b0 := by
      have hpos := C.hB_pos b0 hb0
      have hne1 : b0 ≠ 1 := by intro h1; subst h1; exact hb0_ndvd (one_dvd M)
      omega
    -- Now sum over ALL `T ∈ (Q iLast).powersetCard t` with `d = b0 * ∏ q ∈ T, q ∈ D`!
    let S := (C.Q C.iLast).powersetCard C.t
    have hQi_sub : C.Q C.iLast ⊆ C.QAll := fun q hq =>
      Finset.mem_biUnion.mpr ⟨C.iLast, Finset.mem_univ _, hq⟩
    have hS_img_sub : S.image (fun T => b0 * ∏ q ∈ T, q) ⊆ C.D := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
      have ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
      have hTne : T.Nonempty := Finset.card_pos.mp (by unfold t at hTcard; have := C.he; omega)
      exact C.mul_prod_mem_D hx02 hb0 (Finset.Subset.trans hTsub hQi_sub) hTne
    have hS_inj : Set.InjOn (fun T : Finset ℕ => b0 * ∏ q ∈ T, q) (S : Set (Finset ℕ)) := by
      intro T1 hT1 T2 hT2 heq
      have hP : ∏ q ∈ T1, q = ∏ q ∈ T2, q := Nat.eq_of_mul_eq_mul_left (C.hB_pos b0 hb0) heq
      refine prod_coprime_inj (fun q hq => C.QAll_gt_one hx02 hq)
        (fun q1 hq1 q2 hq2 hne => C.QAll_coprime hq1 hq2 hne) ?_ ?_ hP
      · exact Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powersetCard.mp hT1).1 hQi_sub)
      · exact Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powersetCard.mp hT2).1 hQi_sub)
    refine le_trans (norm_fTerm_le_exp C.D C.hα h (fun d hd => C.D_pos hx02 hd)) ?_
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_le_neg_iff]
    change (C.y C.iLast : ℝ) ^ 5 ≤ C.cAlpha * ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2
    have hsum1 : ∑ T ∈ S, ((centRem h (b0 * ∏ q ∈ T, q) : ℝ) / ((b0 * ∏ q ∈ T, q : ℕ) : ℝ)) ^ 2 ≤
        ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
      rw [← Finset.sum_image (f := fun d => ((centRem h d : ℝ) / (d : ℝ)) ^ 2) (fun a ha b hb h => hS_inj ha hb h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_img_sub (fun _ _ _ => by positivity)
    have hterm : ∀ T ∈ S,
        9 / (16 * (4 * (C.y C.iLast : ℝ)) ^ 2) ≤
          ((centRem h (b0 * ∏ q ∈ T, q) : ℝ) / ((b0 * ∏ q ∈ T, q : ℕ) : ℝ)) ^ 2 := by
      intro T hT
      have ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
      let u := ∏ q ∈ T, q
      have hu_ge : (C.y C.iLast) ^ C.t ≤ u := by
        calc (C.y C.iLast) ^ C.t = ∏ _q ∈ T, C.y C.iLast := by rw [Finset.prod_const, hTcard]
          _ ≤ ∏ q ∈ T, q := Finset.prod_le_prod fun q hq => (C.hQ_mem C.iLast q (hTsub hq)).1
      have hu_pos : 0 < u := lt_of_lt_of_le (pow_pos (by omega) _) hu_ge
      have hu_dvd_M : (u : ℤ) ∣ M := by
        have h1 : u ∣ C.R C.iLast :=
          Finset.prod_dvd_prod_of_subset _ _ id (hQAll_eq ▸ Finset.Subset.trans hTsub hQi_sub)
        exact dvd_trans (Int.natCast_dvd_natCast.mpr h1) hRM
      have hclose : 4 * |h - M| ≤ (u : ℤ) := by
        have h4y : 4 * (C.y C.iLast) ^ (C.t - 2) ≤ (C.y C.iLast) ^ C.t := by
          have hexp : C.t = (C.t - 2) + 2 := by unfold t; have := C.he; omega
          calc 4 * (C.y C.iLast) ^ (C.t - 2) ≤ (C.y C.iLast) ^ 2 * (C.y C.iLast) ^ (C.t - 2) :=
                Nat.mul_le_mul_right _ (by nlinarith : 4 ≤ (C.y C.iLast) ^ 2)
            _ = (C.y C.iLast) ^ C.t := by rw [mul_comm, ← pow_add, ← hexp]
        have h4y_z : 4 * (C.y C.iLast : ℤ) ^ (C.t - 2) ≤ (u : ℤ) := by
          exact_mod_cast le_trans h4y hu_ge
        omega
      have hpert := centRem_perturb_lb hb0_ge2 hu_pos hu_dvd_M hb0_ndvd hclose
      have hpert_r : 3 * (u : ℝ) ≤ 4 * |(centRem h (b0 * u) : ℝ)| := by exact_mod_cast hpert
      have hb0_le : (b0 : ℝ) ≤ 4 * (C.y C.iLast : ℝ) := by exact_mod_cast C.hB_le_z b0 hb0
      have hb0_pos_r : (0 : ℝ) < (b0 : ℝ) := by positivity
      have hu_pos_r : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
      have hfrac : 3 / (4 * (4 * (C.y C.iLast : ℝ))) ≤
          |(centRem h (b0 * u) : ℝ)| / ((b0 * u : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        calc 3 / (4 * (4 * (C.y C.iLast : ℝ)))
            ≤ 3 / (4 * (b0 : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left hb0_le (by norm_num))
          _ = (3 * (u : ℝ)) / (4 * ((b0 : ℝ) * (u : ℝ))) := by field_simp [hb0_pos_r.ne', hu_pos_r.ne']
          _ ≤ (4 * |(centRem h (b0 * u) : ℝ)|) / (4 * ((b0 : ℝ) * (u : ℝ))) :=
              div_le_div_of_nonneg_right hpert_r (by positivity)
          _ = |(centRem h (b0 * u) : ℝ)| / ((b0 : ℝ) * (u : ℝ)) := by field_simp
      have hsq := pow_le_pow_left₀ (by positivity) hfrac 2
      conv_rhs at hsq => rw [div_pow, sq_abs, ← div_pow]
      have hsq_eq : (3 / (4 * (4 * (C.y C.iLast : ℝ)))) ^ 2 =
          9 / (16 * (4 * (C.y C.iLast : ℝ)) ^ 2) := by ring
      rwa [hsq_eq] at hsq
    have hS_lb := card_powersetCard_ge (C.Q C.iLast) C.t (by omega)
    have hsum_lb : ((((C.Q C.iLast).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ)) *
        (9 / (16 * (4 * (C.y C.iLast : ℝ)) ^ 2)) ≤
        ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
      calc _ ≤ (S.card : ℝ) * (9 / (16 * (4 * (C.y C.iLast : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_right hS_lb (by positivity)
        _ = ∑ _T ∈ S, (9 / (16 * (4 * (C.y C.iLast : ℝ)) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ S, ((centRem h (b0 * ∏ q ∈ T, q) : ℝ) / ((b0 * ∏ q ∈ T, q : ℕ) : ℝ)) ^ 2 :=
              Finset.sum_le_sum hterm
        _ ≤ ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := hsum1
    have hmul := mul_le_mul_of_nonneg_left hsum_lb C.cAlpha_pos.le
    rw [mul_assoc] at hdecay_top
    linarith

/-! ### Main Circle Method Theorem (`larsen_theorem4_core`) -/

/-- Cardinality of integer frequencies `h ≠ 0` with `|h| ≤ B` is at most `2 * B`. -/
lemma card_filter_abs_le_le (S : Finset ℤ) (B : ℕ) :
    ((S.filter (fun h => h ≠ 0 ∧ |h| ≤ (B : ℤ))).card : ℝ) ≤ 2 * (B : ℝ) := by
  have hsub : S.filter (fun h => h ≠ 0 ∧ |h| ≤ (B : ℤ)) ⊆
      (Finset.Icc (-(B : ℤ)) (B : ℤ)).erase 0 := by
    intro h hh
    have ⟨_, hne, hle⟩ := Finset.mem_filter.mp hh
    rw [Finset.mem_erase, Finset.mem_Icc]
    exact ⟨hne, abs_le.mp hle⟩
  have hcard : ((Finset.Icc (-(B : ℤ)) (B : ℤ)).erase 0).card = 2 * B := by
    rw [Finset.card_erase_of_mem (by rw [Finset.mem_Icc]; omega), Int.card_Icc]
    omega
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact_mod_cast hle

/-- Core Generalized Larsen Theorem 4: under clean explicit inequalities, `2 ≤ solCount D m r_target`. -/
theorem larsen_theorem4_core
    (hr8 : 12000 < C.r8)
    (h_range2 : (C.y0 : ℝ) *
      Real.exp (-(C.cAlpha * ((C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ))))) ≤ 1 / 8)
    (h_hyp3 : ∀ h : ℤ, (C.y0 : ℤ) ≤ 2 * |h| → |h| ≤ (C.y0 : ℤ) ^ (C.t - 2) →
      (C.r2 : ℝ) ≤ ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2)
    (h_range3 : 2 * (C.y0 : ℝ) ^ (C.t - 2) * Real.exp (-(C.cAlpha * (C.r2 : ℝ))) ≤ 1 / 8)
    (h_card : ∀ i : Fin C.s, 24 * C.t ≤ (C.Q i).card)
    (h_decay_a : ∀ i : Fin C.s, (C.y i : ℝ) ^ 5 ≤
      C.cAlpha * ((((C.Q i).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ) / 2) /
        (((2 : ℝ) ^ C.e) ^ (2 * C.t) * (C.y i : ℝ) ^ 4))
    (h_decay_c : ∀ i : Fin C.s, (C.y i : ℝ) ^ 5 ≤
      C.cAlpha * ((((C.Q i).card : ℝ) / 8) ^ (C.t - 1) / ((C.t - 1).factorial : ℝ)) *
        (9 / (16 * ((2 : ℝ) ^ C.e) ^ 2 * (C.y i : ℝ) ^ 2)))
    (h_decay_top : (C.y C.iLast : ℝ) ^ 5 ≤
      C.cAlpha * ((((C.Q C.iLast).card : ℝ) / 2) ^ C.t / (C.t.factorial : ℝ)) *
        (9 / (16 * (4 * (C.y C.iLast : ℝ)) ^ 2)))
    (h_overlap : ∀ i : Fin C.s, ∀ hi : i.1 + 1 < C.s,
      3 * (C.y ⟨i.1 + 1, hi⟩) ^ (C.t - 2) < C.R i)
    (h_sum_mid : ∀ i : Fin C.s, (C.R i : ℝ) * Real.exp (-((C.y i : ℝ) ^ 5)) ≤
      (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ i.1)
    (h_sum_top : (C.m : ℝ) * Real.exp (-((C.y C.iLast : ℝ) ^ 5)) ≤ 1 / 8)
    (h_main : 4 * (C.m : ℝ) * (max 1 (C.α - 1)) ^ C.D.card ≤ C.α ^ C.D.card) :
    2 ≤ solCount C.D C.m C.r_target := by
  have hx04 : 4 ≤ C.x0 := by
    have hr2 : C.r2 ^ 2 ≤ C.x0 := by unfold r2; simpa [sq] using Nat.sqrt_le C.x0
    have hr4 : C.r4 ^ 2 ≤ C.r2 := by unfold r4; simpa [sq] using Nat.sqrt_le C.r2
    have hr8' : C.r8 ^ 2 ≤ C.r4 := by unfold r8; simpa [sq] using Nat.sqrt_le C.r4
    have h1 : C.r8 ^ 8 ≤ C.x0 := by
      calc C.r8 ^ 8 = ((C.r8 ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ (C.r4 ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hr8' 2) 2
        _ ≤ C.r2 ^ 2 := Nat.pow_le_pow_left hr4 2
        _ ≤ C.x0 := hr2
    have h2 : 4 ≤ C.r8 ^ 8 := le_trans (by omega) (Nat.le_self_pow (by omega : 8 ≠ 0) C.r8)
    omega
  have hx02 : 2 ≤ C.x0 := by omega
  let S0 := (symIco C.m).erase 0
  let S_pos := S0.filter (fun h => |h| ≤ (C.H1 : ℤ))
  let S_rem := S0.filter (fun h => ¬ (|h| ≤ (C.H1 : ℤ)))
  have hsplit : ∑ h ∈ S0, (fTerm C.D C.α h).re =
      ∑ h ∈ S_pos, (fTerm C.D C.α h).re + ∑ h ∈ S_rem, (fTerm C.D C.α h).re :=
    (Finset.sum_filter_add_sum_filter_not S0 _ _).symm
  have hpos_ge : 0 ≤ ∑ h ∈ S_pos, (fTerm C.D C.α h).re :=
    Finset.sum_nonneg fun h hh => (C.range1_re_pos hr8 (Finset.mem_filter.mp hh).2).le
  -- Bound `∑ h ∈ S_rem, ‖fTerm D α h‖ ≤ 1/2` by covering `S_rem` with 4 bands
  let B2 := S_rem.filter (fun h => 2 * |h| < (C.y0 : ℤ))
  let B3 := S_rem.filter (fun h => (C.y0 : ℤ) ≤ 2 * |h| ∧ |h| ≤ (C.y0 : ℤ) ^ (C.t - 2))
  let B4 : Fin C.s → Finset ℤ := fun i =>
    S_rem.filter (fun h => (C.y i : ℤ) ^ (C.t - 2) < |h| ∧ 3 * |h| ≤ (C.R i : ℤ))
  let B4_top := S_rem.filter (fun h => (C.R C.iLast : ℤ) < 3 * |h|)
  have hcover : S_rem ⊆ B2 ∪ B3 ∪ (Finset.univ.biUnion B4) ∪ B4_top := by
    intro h hh
    by_cases h2 : 2 * |h| < (C.y0 : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hh, h2⟩)))
    · push Not at h2
      by_cases h3 : |h| ≤ (C.y0 : ℤ) ^ (C.t - 2)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hh, h2, h3⟩)))
      · push Not at h3
        by_cases htop : (C.R C.iLast : ℤ) < 3 * |h|
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, htop⟩)
        · push Not at htop
          -- Find the SMALLEST `i : Fin C.s` with `3 * |h| ≤ R i`!
          have hex : ∃ k : ℕ, ∃ hk : k < C.s, 3 * |h| ≤ (C.R ⟨k, hk⟩ : ℤ) :=
            ⟨C.iLast.1, C.iLast.2, htop⟩
          classical
          let k0 := Nat.find hex
          have hk0_spec := Nat.find_spec hex
          obtain ⟨hk0_lt, hk0_le⟩ := hk0_spec
          have hk0_gt : (C.y ⟨k0, hk0_lt⟩ : ℤ) ^ (C.t - 2) < |h| := by
            rcases eq_or_ne k0 0 with h0 | hne0
            · have hk0_eq : (⟨k0, hk0_lt⟩ : Fin C.s) = C.i0 := Fin.ext h0
              rw [hk0_eq]; exact h3
            · have hprev_lt : k0 - 1 < k0 := by omega
              have hprev_s : k0 - 1 < C.s := by omega
              have hnot := Nat.find_min hex hprev_lt
              push Not at hnot
              have hprev_gt : (C.R ⟨k0 - 1, hprev_s⟩ : ℤ) < 3 * |h| := hnot hprev_s
              have hov := h_overlap ⟨k0 - 1, hprev_s⟩ (by omega : k0 - 1 + 1 < C.s)
              have heq_idx : (⟨k0 - 1 + 1, by omega⟩ : Fin C.s) = ⟨k0, hk0_lt⟩ := Fin.ext (by dsimp only; omega)
              rw [heq_idx] at hov
              have hov_z : 3 * (C.y ⟨k0, hk0_lt⟩ : ℤ) ^ (C.t - 2) < (C.R ⟨k0 - 1, hprev_s⟩ : ℤ) := by
                exact_mod_cast hov
              omega
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨k0, hk0_lt⟩, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨hh, hk0_gt, hk0_le⟩⟩))
  -- Sum bounds on each band
  have hsum_B2 : ∑ h ∈ B2, ‖fTerm C.D C.α h‖ ≤ 1 / 8 := by
    have hcard : (B2.card : ℝ) ≤ (C.y0 : ℝ) := by
      have hsub : B2 ⊆ S_rem.filter (fun h => h ≠ 0 ∧ |h| ≤ ((C.y0 / 2 : ℕ) : ℤ)) := by
        intro h hh
        have ⟨hrem, h2⟩ := Finset.mem_filter.mp hh
        have hne : h ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hrem).1).1
        exact Finset.mem_filter.mpr ⟨hrem, hne, by omega⟩
      have h1 : (B2.card : ℝ) ≤ 2 * ((C.y0 / 2 : ℕ) : ℝ) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (card_filter_abs_le_le S_rem (C.y0 / 2))
      have h2 : 2 * (C.y0 / 2) ≤ C.y0 := Nat.mul_div_le C.y0 2
      have h2r : 2 * ((C.y0 / 2 : ℕ) : ℝ) ≤ (C.y0 : ℝ) := by exact_mod_cast h2
      linarith
    calc ∑ h ∈ B2, ‖fTerm C.D C.α h‖
        ≤ ∑ _h ∈ B2, Real.exp (-(C.cAlpha * ((C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ))))) :=
          Finset.sum_le_sum fun h hh => by
            have ⟨hrem, h2⟩ := Finset.mem_filter.mp hh
            have h1 : (C.H1 : ℤ) < |h| := not_le.mp (Finset.mem_filter.mp hrem).2
            exact C.range2_norm_le hx04 h1 h2
      _ = (B2.card : ℝ) * Real.exp (-(C.cAlpha * ((C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ))))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C.y0 : ℝ) * Real.exp (-(C.cAlpha * ((C.r8 : ℝ) ^ 2 / (40 * (4 : ℝ) ^ C.e * Real.log (C.x0 : ℝ))))) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ ≤ 1 / 8 := h_range2
  have hsum_B3 : ∑ h ∈ B3, ‖fTerm C.D C.α h‖ ≤ 1 / 8 := by
    have hcard : (B3.card : ℝ) ≤ 2 * (C.y0 : ℝ) ^ (C.t - 2) := by
      have hsub : B3 ⊆ S_rem.filter (fun h => h ≠ 0 ∧ |h| ≤ ((C.y0 ^ (C.t - 2) : ℕ) : ℤ)) := by
        intro h hh
        have ⟨hrem, _, hle⟩ := Finset.mem_filter.mp hh
        have hne : h ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hrem).1).1
        exact Finset.mem_filter.mpr ⟨hrem, hne, by exact_mod_cast hle⟩
      have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
        (card_filter_abs_le_le S_rem (C.y0 ^ (C.t - 2)))
      simpa using h1
    calc ∑ h ∈ B3, ‖fTerm C.D C.α h‖
        ≤ ∑ _h ∈ B3, Real.exp (-(C.cAlpha * (C.r2 : ℝ))) :=
          Finset.sum_le_sum fun h hh => by
            have ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hh
            refine le_trans (norm_fTerm_le_exp C.D C.hα h (fun d hd => C.D_pos hx02 hd)) ?_
            apply Real.exp_le_exp.mpr
            rw [neg_mul, neg_le_neg_iff]
            exact mul_le_mul_of_nonneg_left (h_hyp3 h hlo hhi) C.cAlpha_pos.le
      _ = (B3.card : ℝ) * Real.exp (-(C.cAlpha * (C.r2 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (C.y0 : ℝ) ^ (C.t - 2) * Real.exp (-(C.cAlpha * (C.r2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ ≤ 1 / 8 := h_range3
  have hsum_B4 : ∑ h ∈ Finset.univ.biUnion B4, ‖fTerm C.D C.α h‖ ≤ 1 / 8 := by
    have hbi : ∑ h ∈ Finset.univ.biUnion B4, ‖fTerm C.D C.α h‖ ≤
        ∑ i : Fin C.s, ∑ h ∈ B4 i, ‖fTerm C.D C.α h‖ :=
      sum_biUnion_le_of_nonneg fun _ _ => norm_nonneg _
    have hband : ∀ i : Fin C.s, ∑ h ∈ B4 i, ‖fTerm C.D C.α h‖ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ i.1 := by
      intro i
      have hcard : ((B4 i).card : ℝ) ≤ (C.R i : ℝ) := by
        have hsub : B4 i ⊆ S_rem.filter (fun h => h ≠ 0 ∧ |h| ≤ ((C.R i / 3 : ℕ) : ℤ)) := by
          intro h hh
          have ⟨hrem, _, hle⟩ := Finset.mem_filter.mp hh
          have hne : h ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hrem).1).1
          exact Finset.mem_filter.mpr ⟨hrem, hne, by omega⟩
        have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
          (card_filter_abs_le_le S_rem (C.R i / 3))
        have h2 : 2 * (C.R i / 3) ≤ C.R i := by omega
        have h2r : 2 * ((C.R i / 3 : ℕ) : ℝ) ≤ (C.R i : ℝ) := by exact_mod_cast h2
        linarith
      calc ∑ h ∈ B4 i, ‖fTerm C.D C.α h‖
          ≤ ∑ _h ∈ B4 i, Real.exp (-((C.y i : ℝ) ^ 5)) :=
            Finset.sum_le_sum fun h hh => by
              have ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hh
              exact C.range4_mid_norm_le hx04 i (h_card i) (h_decay_a i) (h_decay_c i) hlo hhi
        _ = ((B4 i).card : ℝ) * Real.exp (-((C.y i : ℝ) ^ 5)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C.R i : ℝ) * Real.exp (-((C.y i : ℝ) ^ 5)) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
        _ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ i.1 := h_sum_mid i
    calc ∑ h ∈ Finset.univ.biUnion B4, ‖fTerm C.D C.α h‖
        ≤ ∑ i : Fin C.s, ∑ h ∈ B4 i, ‖fTerm C.D C.α h‖ := hbi
      _ ≤ ∑ i : Fin C.s, (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ i.1 := Finset.sum_le_sum fun i _ => hband i
      _ = (1 / 16 : ℝ) * ∑ i : Fin C.s, (1 / 2 : ℝ) ^ i.1 := by rw [← Finset.mul_sum]
      _ ≤ (1 / 16 : ℝ) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ k) C.s]
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ C.s := by positivity
          have hrew : ((1 / 2 : ℝ) ^ C.s - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ C.s := by ring
          linarith
      _ = 1 / 8 := by norm_num
  have hsum_top : ∑ h ∈ B4_top, ‖fTerm C.D C.α h‖ ≤ 1 / 8 := by
    have hcard : (B4_top.card : ℝ) ≤ (C.m : ℝ) := by
      have hsub : B4_top ⊆ symIco C.m := fun h hh =>
        Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1
      have h1 := Finset.card_le_card hsub
      rw [card_symIco] at h1
      exact_mod_cast h1
    calc ∑ h ∈ B4_top, ‖fTerm C.D C.α h‖
        ≤ ∑ _h ∈ B4_top, Real.exp (-((C.y C.iLast : ℝ) ^ 5)) :=
          Finset.sum_le_sum fun h hh => by
            have ⟨hrem, hlo⟩ := Finset.mem_filter.mp hh
            have hsym : h ∈ symIco C.m := Finset.mem_of_mem_erase (Finset.mem_filter.mp hrem).1
            exact C.range4_top_norm_le hx04 (h_card C.iLast) (h_decay_a C.iLast)
              (h_decay_c C.iLast) h_decay_top hlo (two_mul_abs_le_of_mem_symIco hsym)
      _ = (B4_top.card : ℝ) * Real.exp (-((C.y C.iLast : ℝ) ^ 5)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C.m : ℝ) * Real.exp (-((C.y C.iLast : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ ≤ 1 / 8 := h_sum_top
  -- Combine all 4 bands via subadditivity
  have hsum_rem_norm : ∑ h ∈ S_rem, ‖fTerm C.D C.α h‖ ≤ 1 / 2 := by
    have h1 : ∑ h ∈ S_rem, ‖fTerm C.D C.α h‖ ≤
        ∑ h ∈ B2 ∪ B3 ∪ (Finset.univ.biUnion B4) ∪ B4_top, ‖fTerm C.D C.α h‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => norm_nonneg _)
    have h2 := sum_union_le_of_nonneg (s := B2 ∪ B3 ∪ Finset.univ.biUnion B4) (t := B4_top)
      (f := fun h => ‖fTerm C.D C.α h‖) (fun _ _ => norm_nonneg _)
    have h3 := sum_union_le_of_nonneg (s := B2 ∪ B3) (t := Finset.univ.biUnion B4)
      (f := fun h => ‖fTerm C.D C.α h‖) (fun _ _ => norm_nonneg _)
    have h4 := sum_union_le_of_nonneg (s := B2) (t := B3)
      (f := fun h => ‖fTerm C.D C.α h‖) (fun _ _ => norm_nonneg _)
    linarith
  have hsum_rem_re : -(1 / 2 : ℝ) ≤ ∑ h ∈ S_rem, (fTerm C.D C.α h).re := by
    have hle : ∑ h ∈ S_rem, -‖fTerm C.D C.α h‖ ≤ ∑ h ∈ S_rem, (fTerm C.D C.α h).re :=
      Finset.sum_le_sum fun h _ => by
        have := Complex.abs_re_le_norm (fTerm C.D C.α h)
        linarith [(abs_le.mp this).1]
    rw [Finset.sum_neg_distrib] at hle
    linarith
  -- Finish via `weightedSolCount_eq_re_sum` and `weightedSolCount_le_solCount`
  have hW_eq := weightedSolCount_eq_re_sum C.D C.m C.r_target C.α C.hm_pos C.hα
    (fun d hd => C.D_pos hx02 hd) (fun _ hd => C.D_dvd_m hd) C.hw_eq
  have hW_le := weightedSolCount_le_solCount C.D C.m C.r_target C.hα
  have hW_ge : (C.α ^ C.D.card / (C.m : ℝ)) * (1 / 2) ≤ weightedSolCount C.D C.m C.r_target C.α := by
    rw [hW_eq]
    have hα_pos : 0 < C.α := by linarith [C.hα]
    have hcoeff_nn : 0 ≤ C.α ^ C.D.card / (C.m : ℝ) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
    change 1 / 2 ≤ 1 + ∑ h ∈ S0, (fTerm C.D C.α h).re
    linarith
  have hsol_ge : (2 : ℝ) ≤ (solCount C.D C.m C.r_target : ℝ) := by
    have hm_pos_r : (0 : ℝ) < (C.m : ℝ) := Nat.cast_pos.mpr C.hm_pos
    have hmax_pos : (0 : ℝ) < (max 1 (C.α - 1)) ^ C.D.card :=
      pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    have h1 : (C.α ^ C.D.card / (C.m : ℝ)) * (1 / 2) ≤
        (max 1 (C.α - 1)) ^ C.D.card * (solCount C.D C.m C.r_target : ℝ) :=
      le_trans hW_ge hW_le
    have h2 : C.α ^ C.D.card ≤
        2 * (C.m : ℝ) * (max 1 (C.α - 1)) ^ C.D.card * (solCount C.D C.m C.r_target : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (C.m : ℝ))
      have hlhs : 2 * (C.m : ℝ) * ((C.α ^ C.D.card / (C.m : ℝ)) * (1 / 2)) = C.α ^ C.D.card := by
        field_simp [hm_pos_r.ne']
      linarith
    have hden_pos : (0 : ℝ) < 2 * (C.m : ℝ) * (max 1 (C.α - 1)) ^ C.D.card := by positivity
    nlinarith
  exact_mod_cast hsol_ge

/-- Exact rational subset corollary: when `2 ≤ solCount D m r_target`, `w D < 1`, and `0 < r_target < m`,
there exist two distinct subsets `D1, D2 ⊆ D` with `w D1 = w D2 = r_target / m`. -/
theorem exists_two_subsets_of_solCount (D : Finset ℕ) (m : ℕ) (r_target : ℤ)
    (hm : 0 < m) (hD_pos : ∀ d ∈ D, 0 < d) (hD_dvd : ∀ d ∈ D, d ∣ m)
    (hw_lt : w D < 1) (hr_pos : 0 < r_target) (hr_lt : r_target < (m : ℤ))
    (hsol : 2 ≤ solCount D m r_target) :
    ∃ D1 D2 : Finset ℕ, D1 ⊆ D ∧ D2 ⊆ D ∧ D1 ≠ D2 ∧
      w D1 = (r_target : ℝ) / (m : ℝ) ∧ w D2 = (r_target : ℝ) / (m : ℝ) := by
  unfold solCount at hsol
  let Sols := D.powerset.filter (fun D' => (m : ℤ) ∣ ((∑ d ∈ D', ((m / d : ℕ) : ℤ)) - r_target))
  have h1lt : 1 < Sols.card := by change 2 ≤ Sols.card at hsol; omega
  obtain ⟨D1, hD1, D2, hD2, hne⟩ := Finset.one_lt_card.mp h1lt
  have hexact : ∀ D' ∈ Sols,
      D' ⊆ D ∧ w D' = (r_target : ℝ) / (m : ℝ) := by
    intro D' hD'
    have ⟨hpow, hdvd⟩ := Finset.mem_filter.mp hD'
    have hsub : D' ⊆ D := Finset.mem_powerset.mp hpow
    refine ⟨hsub, ?_⟩
    rcases hdvd with ⟨k, hk⟩
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hw_eq : w D' - (r_target : ℝ) / (m : ℝ) = (k : ℝ) := by
      have hk_r : (∑ d ∈ D', ((m / d : ℕ) : ℝ)) - (r_target : ℝ) = (m : ℝ) * (k : ℝ) := by
        have hc := congr_arg (Int.cast : ℤ → ℝ) hk
        rw [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hc
        simpa only [Int.cast_natCast] using hc
      have hsum : (∑ d ∈ D', ((m / d : ℕ) : ℝ)) / (m : ℝ) = w D' := by
        unfold w
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hD_pos d (hsub hd))
        rw [Nat.cast_div (hD_dvd d (hsub hd)) hd_pos.ne']
        field_simp [hm_ne, hd_pos.ne']
      rw [← hsum, ← sub_div, hk_r]
      field_simp [hm_ne]
    have hw_nn : 0 ≤ w D' := Finset.sum_nonneg fun _ _ => by positivity
    have hw_le : w D' ≤ w D :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hr_pos_r : 0 < (r_target : ℝ) / (m : ℝ) :=
      div_pos (by exact_mod_cast hr_pos) (Nat.cast_pos.mpr hm)
    have hr_lt_r : (r_target : ℝ) / (m : ℝ) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr hm)]; exact_mod_cast hr_lt
    have hk_lt1 : (k : ℝ) < 1 := by linarith
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
    have hk0 : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hk_lt1
      have h2 : -1 < k := by exact_mod_cast hk_gt
      omega
    subst hk0; simp at hw_eq; linarith
  obtain ⟨h1sub, h1eq⟩ := hexact D1 hD1
  obtain ⟨h2sub, h2eq⟩ := hexact D2 hD2
  exact ⟨D1, D2, h1sub, h2sub, hne, h1eq, h2eq⟩

end CircleMethodData

end JSP000264
