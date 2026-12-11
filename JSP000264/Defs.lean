import Mathlib

open Filter Set Finset
open scoped Topology

namespace JSP000264

/-! ### Canonical definitions for Erdős Problem #318 (JSP-000264) -/

/-- A set `A : Set ℕ` has Erdős property `P₁` if for every nonconstant sign assignment
`f : A \ {0} → {-1, 1}`, there exists a finite nonempty subset `S ⊆ A \ {0}` such that
`∑ n ∈ S, f n / n = 0`. Matches `FormalConjectures/ErdosProblems/318.lean` verbatim. -/
def P₁ (A : Set ℕ) : Prop := ∀ (f : ℕ → ℝ),
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) →
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1) →
  Set.range f ⊆ {1, -1} →
  ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ A \ {0} ∧ ∑ n ∈ S, f n / n = 0

/-- Partial natural density of `S` below `b` (matching `FormalConjecturesForMathlib`). -/
noncomputable abbrev partialDensity (S : Set ℕ) (A : Set ℕ := Set.univ) (b : ℕ) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

/-- Natural density of `S` (relative to `A`, default `Set.univ`). -/
def HasDensity (S : Set ℕ) (α : ℝ) (A : Set ℕ := Set.univ) : Prop :=
  Tendsto (fun b : ℕ => partialDensity S A b) atTop (𝓝 α)

/-- Positive natural density of `S` (relative to `A`, default `Set.univ`). -/
def HasPosDensity (S : Set ℕ) (A : Set ℕ := Set.univ) : Prop :=
  ∃ α > 0, HasDensity S α A

/-- An arithmetic progression of length `l : ℕ∞` with first term `a` and common difference `d`
(matching `FormalConjecturesForMathlib`). -/
def IsAPOfLengthWith (s : Set ℕ) (l : ℕ∞) (a d : ℕ) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- Existence of first term and difference making `s` an AP of length `l`. -/
def IsAPOfLength (s : Set ℕ) (l : ℕ∞) : Prop :=
  ∃ a d, IsAPOfLengthWith s l a d

/-- Sum of reciprocals of a finite set of natural numbers (as a real number). -/
noncomputable def w (S : Finset ℕ) : ℝ := ∑ a ∈ S, (1 : ℝ) / (a : ℝ)

/-- Sum of reciprocals as an exact rational number. -/
def wQ (S : Finset ℕ) : ℚ := ∑ a ∈ S, (1 : ℚ) / (a : ℚ)

lemma wQ_cast (S : Finset ℕ) : (wQ S : ℝ) = w S := by
  unfold wQ w; push_cast; rfl

lemma w_union_disjoint {S T : Finset ℕ} (h : Disjoint S T) :
    w (S ∪ T) = w S + w T := by
  unfold w; exact Finset.sum_union h

lemma w_sdiff {S T : Finset ℕ} (h : T ⊆ S) :
    w (S \ T) = w S - w T := by
  have h1 : w (S \ T) + w T = w S := by
    rw [← w_union_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]
  linarith

lemma w_nonneg (S : Finset ℕ) : 0 ≤ w S := by
  unfold w; exact Finset.sum_nonneg fun _ _ => by positivity

lemma w_pos {S : Finset ℕ} (hne : S.Nonempty) (hpos : ∀ a ∈ S, 0 < a) : 0 < w S := by
  unfold w
  refine Finset.sum_pos (fun a ha => ?_) hne
  have := hpos a ha
  positivity

lemma w_mono {S T : Finset ℕ} (h : S ⊆ T) : w S ≤ w T := by
  unfold w
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

/-! ### Partition characterization and scaling invariance of `P₁` -/

/-- Property `P₁ A` holds if and only if for every partition of `A \ {0}` into two nonempty
disjoint sets `X, Y`, there exist finite nonempty subsets `X' ⊆ X` and `Y' ⊆ Y` with
`w X' = w Y'`. -/
lemma P₁_of_partition {A : Set ℕ}
    (h : ∀ X Y : Set ℕ, X.Nonempty → Y.Nonempty → X ∪ Y = A \ {0} → Disjoint X Y →
      ∃ X' Y' : Finset ℕ, X'.Nonempty ∧ Y'.Nonempty ∧ (↑X' : Set ℕ) ⊆ X ∧ (↑Y' : Set ℕ) ⊆ Y ∧
        w X' = w Y') : P₁ A := by
  intro f hne1 hne_neg1 hrange
  let X : Set ℕ := {n ∈ A \ {0} | f n = 1}
  let Y : Set ℕ := {n ∈ A \ {0} | f n = -1}
  have hf_val : ∀ n, f n = 1 ∨ f n = -1 := fun n => by
    have := hrange ⟨n, rfl⟩
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hXne : X.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hne_neg1
    funext ⟨n, hn⟩
    rcases hf_val n with h1 | hm1
    · exfalso; have : n ∈ X := ⟨hn, h1⟩; rw [hemp] at this; exact this
    · exact hm1
  have hYne : Y.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hne1
    funext ⟨n, hn⟩
    rcases hf_val n with h1 | hm1
    · exact h1
    · exfalso; have : n ∈ Y := ⟨hn, hm1⟩; rw [hemp] at this; exact this
  have hunion : X ∪ Y = A \ {0} := by
    ext n; simp only [X, Y, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases hf_val n with h1 | hm1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, hm1⟩
  have hdisj : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro n h1 h2
    have e1 : f n = 1 := h1.2
    have e2 : f n = -1 := h2.2
    linarith
  obtain ⟨X', Y', hX'ne, hY'ne, hX'sub, hY'sub, hw⟩ := h X Y hXne hYne hunion hdisj
  have hdisj' : Disjoint X' Y' := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    exact Set.disjoint_left.mp hdisj (hX'sub hn1) (hY'sub hn2)
  refine ⟨X' ∪ Y', hX'ne.mono Finset.subset_union_left, ?_, ?_⟩
  · rw [Finset.coe_union, Set.union_subset_iff]
    exact ⟨hX'sub.trans (fun n hn => hn.1), hY'sub.trans (fun n hn => hn.1)⟩
  · rw [Finset.sum_union hdisj']
    have hsumX : ∑ n ∈ X', f n / (n : ℝ) = w X' := by
      unfold w
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(hX'sub hn).2]
    have hsumY : ∑ n ∈ Y', f n / (n : ℝ) = -w Y' := by
      unfold w
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(hY'sub hn).2, neg_div]
    rw [hsumX, hsumY, hw, add_neg_cancel]

/-- If `B ⊆ A` and `P₁ B` fails, wait: monotonicity doesn't hold in general,
but scaling by a positive integer `g` preserves `P₁` identically. -/
lemma P₁_of_scale {A : Set ℕ} {g : ℕ} (hg : 0 < g) (hP : P₁ A) :
    P₁ ((fun n => g * n) '' A) := by
  intro f hne1 hne_neg1 hrange
  let f' : ℕ → ℝ := fun n => f (g * n)
  have hne1' : f' ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) := by
    intro h
    apply hne1
    funext ⟨m, hm⟩
    rcases hm.1 with ⟨n, hnA, rfl⟩
    have hn0 : n ≠ 0 := by intro h0; subst h0; simp at hm
    exact congr_fun h ⟨n, hnA, hn0⟩
  have hne_neg1' : f' ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1) := by
    intro h
    apply hne_neg1
    funext ⟨m, hm⟩
    rcases hm.1 with ⟨n, hnA, rfl⟩
    have hn0 : n ≠ 0 := by intro h0; subst h0; simp at hm
    exact congr_fun h ⟨n, hnA, hn0⟩
  have hrange' : Set.range f' ⊆ {1, -1} := by
    rintro y ⟨n, rfl⟩
    exact hrange ⟨g * n, rfl⟩
  obtain ⟨S, hSne, hSsub, hSsum⟩ := hP f' hne1' hne_neg1' hrange'
  have hinj : Function.Injective (fun n : ℕ => g * n) := mul_right_injective₀ hg.ne'
  refine ⟨S.image (fun n => g * n), hSne.image _, ?_, ?_⟩
  · intro m hm
    rw [Finset.coe_image] at hm
    rcases hm with ⟨n, hn, rfl⟩
    have hn' := hSsub hn
    refine ⟨⟨n, hn'.1, rfl⟩, ?_⟩
    simp only [Set.mem_singleton_iff]
    exact mul_ne_zero hg.ne' hn'.2
  · rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    have hrewrite : ∑ n ∈ S, f (g * n) / ((g * n : ℕ) : ℝ) =
        (1 / (g : ℝ)) * ∑ n ∈ S, f' n / (n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [f', Nat.cast_mul]
      ring
    rw [hrewrite, hSsum, mul_zero]

/-! ### Part 1: Single even element obstruction & positive density counterexample -/

/-- For any infinite set `A` containing exactly one positive even number, `A` does not have
property `P₁` (Erdős, cited in Sattler 1982). -/
theorem erdos_318_contain_single_even {A : Set ℕ} (hA : A.Infinite)
    (hA' : {n | n ∈ A \ {0} ∧ Even n}.ncard = 1) : ¬ P₁ A := by
  intro hP
  obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp hA'
  have he_mem : e ∈ {n | n ∈ A \ {0} ∧ Even n} := by rw [he_eq]; exact Set.mem_singleton e
  have heA : e ∈ A \ {0} := he_mem.1
  have he_even : Even e := he_mem.2
  have he_pos : 0 < e := Nat.pos_of_ne_zero heA.2
  have huniq : ∀ n ∈ A \ {0}, Even n → n = e := fun n hn hev => by
    have : n ∈ ({e} : Set ℕ) := he_eq ▸ ⟨hn, hev⟩
    exact Set.mem_singleton_iff.mp this
  -- Find an odd element in `A \ {0}` since `A` is infinite
  have hodd_ex : ∃ u ∈ A \ {0}, Odd u := by
    have hinf' : (A \ {0}).Infinite := hA.sdiff (Set.finite_singleton 0)
    have hinf2 : ((A \ {0}) \ {e}).Infinite := hinf'.sdiff (Set.finite_singleton e)
    obtain ⟨u, hu⟩ := hinf2.nonempty
    refine ⟨u, hu.1, ?_⟩
    rw [Nat.odd_iff]
    by_contra hne
    have hev : Even u := Nat.even_iff.mpr (by omega)
    exact hu.2 (huniq u hu.1 hev)
  obtain ⟨u, huA, hu_odd⟩ := hodd_ex
  have hue : u ≠ e := by
    intro h; subst h
    exact (Nat.not_even_iff_odd.mpr hu_odd) he_even
  -- Define `f n = 1` if `n = e` else `-1`
  classical
  let f : ℕ → ℝ := fun n => if n = e then 1 else -1
  have hne1 : f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) := by
    intro h
    have := congr_fun h ⟨u, huA⟩
    simp only [Function.comp_apply, f, hue, ↓reduceIte] at this
    linarith
  have hne_neg1 : f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1) := by
    intro h
    have := congr_fun h ⟨e, heA⟩
    simp only [Function.comp_apply, f, ↓reduceIte] at this
    linarith
  have hrange : Set.range f ⊆ {1, -1} := by
    rintro y ⟨n, rfl⟩
    dsimp only [f]; split_ifs <;> simp
  obtain ⟨S, hSne, hSsub, hSsum⟩ := hP f hne1 hne_neg1 hrange
  -- `e` must belong to `S`, otherwise all summands are strictly negative
  have heS : e ∈ S := by
    by_contra he_not
    have hneg : ∑ n ∈ S, f n / (n : ℝ) < 0 := by
      refine Finset.sum_neg (fun n hn => ?_) hSne
      have hne_e : n ≠ e := fun h => he_not (h ▸ hn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hSsub hn).2)
      simp only [f, hne_e, ↓reduceIte]
      exact div_neg_of_neg_of_pos (by norm_num) hn_pos
    linarith
  -- Isolate `e` from `S' = S.erase e`, where every element of `S'` is odd
  set S' := S.erase e
  have hS'_odd : ∀ n ∈ S', Odd n := by
    intro n hn
    have hnS : n ∈ S := Finset.mem_of_mem_erase hn
    have hne_e : n ≠ e := Finset.ne_of_mem_erase hn
    rw [Nat.odd_iff]
    by_contra hne
    exact hne_e (huniq n (hSsub hnS) (Nat.even_iff.mpr (by omega)))
  have hsum_eq : (1 : ℝ) / (e : ℝ) = ∑ n ∈ S', (1 : ℝ) / (n : ℝ) := by
    have hsplit := Finset.add_sum_erase S (fun n => f n / (n : ℝ)) heS
    have hfe : f e / (e : ℝ) = 1 / (e : ℝ) := by simp [f]
    have hrest : ∑ n ∈ S', f n / (n : ℝ) = - ∑ n ∈ S', (1 : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hne_e : n ≠ e := Finset.ne_of_mem_erase hn
      simp only [f, hne_e, ↓reduceIte, neg_div]
    linarith
  -- Multiply by `P = ∏ n ∈ S', n` (an odd integer!) and `e` to get a parity contradiction
  let P : ℕ := ∏ n ∈ S', n
  have hP_odd : Odd P := by
    have haux : ∀ T : Finset ℕ, (∀ n ∈ T, Odd n) → Odd (∏ n ∈ T, n) := fun T => by
      induction T using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hT
        rw [Finset.prod_cons]
        exact (hT a (Finset.mem_cons_self a s)).mul
          (ih (fun n hn => hT n (Finset.mem_cons_of_mem hn)))
    exact haux S' hS'_odd
  have hP_pos : 0 < P := Nat.pos_of_ne_zero (by intro h; rw [h] at hP_odd; simp at hP_odd)
  have hdiv : ∀ n ∈ S', n ∣ P := fun n hn => Finset.dvd_prod_of_mem _ hn
  have hnat_eq : (P : ℝ) = (e : ℝ) * ((∑ n ∈ S', P / n : ℕ) : ℝ) := by
    have h1 : (P : ℝ) * ((1 : ℝ) / (e : ℝ)) = (P : ℝ) * ∑ n ∈ S', (1 : ℝ) / (n : ℝ) := by
      rw [hsum_eq]
    have h2 : (P : ℝ) * ∑ n ∈ S', (1 : ℝ) / (n : ℝ) = ((∑ n ∈ S', P / n : ℕ) : ℝ) := by
      rw [Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hSsub (Finset.mem_of_mem_erase hn)).2)
      rw [Nat.cast_div (hdiv n hn) hn_pos.ne']
      ring
    have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
    rw [h2] at h1
    field_simp [he_ne] at h1
    linarith
  have hnat : P = e * ∑ n ∈ S', P / n := by exact_mod_cast hnat_eq
  have hP_even : Even P := by
    rw [hnat]
    exact he_even.mul_right _
  exact (Nat.not_even_iff_odd.mpr hP_odd) hP_even

/-- There exists a set `A ⊆ ℕ` with positive natural density (`1/2`) that does not have
property `P₁`. Matches `FormalConjectures/ErdosProblems/318.lean` (`erdos_318.parts.i`). -/
theorem erdos_318_parts_i : ∃ A : Set ℕ, HasPosDensity A ∧ ¬ P₁ A := by
  let A : Set ℕ := insert 2 {n : ℕ | Odd n}
  refine ⟨A, ?_, ?_⟩
  · -- Density of `A` is `1/2`
    refine ⟨1 / 2, by norm_num, ?_⟩
    rw [HasDensity]
    -- Show `partialDensity A Set.univ b → 1/2`
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N 4, fun b hb => ?_⟩
    have hb4 : 4 ≤ b := le_trans (le_max_right _ _) hb
    have hbN : N ≤ b := le_trans (le_max_left _ _) hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    -- Exact cardinalities using Finset.range
    have hIio : (Set.univ ∩ Set.Iio b).ncard = b := by
      rw [Set.univ_inter]
      have hcoe : (Finset.range b : Set ℕ) = Set.Iio b := by ext x; simp
      rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]
    have hA_card : ((A ∩ Set.univ) ∩ Set.Iio b).ncard = b / 2 + 1 := by
      rw [Set.inter_univ]
      let F : Finset ℕ := insert 2 ((Finset.range b).filter Odd)
      have hF : (F : Set ℕ) = A ∩ Set.Iio b := by
        ext x
        simp only [F, A, Finset.coe_insert, Finset.coe_filter, Finset.mem_range,
          Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio]
        constructor
        · rintro (rfl | ⟨hxb, hodd⟩)
          · exact ⟨Or.inl rfl, by omega⟩
          · exact ⟨Or.inr hodd, hxb⟩
        · rintro ⟨rfl | hodd, hxb⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxb, hodd⟩
      rw [← hF, Set.ncard_coe_finset]
      have h2_not : 2 ∉ (Finset.range b).filter Odd := by
        simp [Nat.odd_iff]
      rw [Finset.card_insert_of_notMem h2_not]
      have hodd_card : ((Finset.range b).filter Odd).card = b / 2 := by
        have hbij : ((Finset.range b).filter Odd) = (Finset.range (b / 2)).image (fun k => 2 * k + 1) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.odd_iff]
          constructor
          · rintro ⟨hxb, hmod⟩; exact ⟨x / 2, by omega, by omega⟩
          · rintro ⟨k, hkb, rfl⟩; exact ⟨by omega, by omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
      rw [hodd_card]
    rw [Real.dist_eq, partialDensity, hIio, hA_card]
    have hdiv_lo : (b : ℝ) / 2 - 1 ≤ ((b / 2 : ℕ) : ℝ) := by
      have : 2 * (b / 2) + 1 ≥ b := by omega
      have h' : (2 : ℝ) * ((b / 2 : ℕ) : ℝ) + 1 ≥ (b : ℝ) := by exact_mod_cast this
      linarith
    have hdiv_hi : ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) / 2 := by
      have : 2 * (b / 2) ≤ b := by omega
      have h' : (2 : ℝ) * ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
      linarith
    have hdiff_abs : |(((b / 2 + 1 : ℕ) : ℝ) / (b : ℝ) - 1 / 2)| ≤ 1 / (b : ℝ) := by
      rw [abs_le]
      push_cast
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hb_pos]
        have : (-(1 / (b : ℝ)) + 1 / 2) * (b : ℝ) = (b : ℝ) / 2 - 1 := by field_simp; ring
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hb_pos]
        have : (1 / (b : ℝ) + 1 / 2) * (b : ℝ) = 1 + (b : ℝ) / 2 := by field_simp
        linarith
    have h1b : 1 / (b : ℝ) < ε := by
      have hN' : (2 / ε) < (b : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hbN)
      rw [div_lt_iff₀ hb_pos]
      have h1 : 2 < (b : ℝ) * ε := (div_lt_iff₀ hε).mp hN'
      linarith
    linarith
  · -- `¬ P₁ A` via `erdos_318_contain_single_even`
    apply erdos_318_contain_single_even
    · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
        (fun x y h => by dsimp only at h; omega) (fun k => Or.inr ⟨k, rfl⟩)
    · have hset : {n | n ∈ A \ {0} ∧ Even n} = {2} := by
        ext n
        simp only [A, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨rfl | hodd, _⟩, hev⟩
          · rfl
          · exact absurd hev (Nat.not_even_iff_odd.mpr hodd)
        · rintro rfl
          exact ⟨⟨Or.inl rfl, by decide⟩, ⟨1, rfl⟩⟩
      rw [hset, Set.ncard_singleton]

/-- The set of all squares does not have property `P₁` (since `∑_{k ≥ 2} 1/k^2 < 1`).
Matches `FormalConjectures/ErdosProblems/318.lean` (`erdos_318.variants.squares`). -/
theorem erdos_318_squares : ¬ P₁ {n : ℕ | IsSquare n} := by
  intro hP
  classical
  let f : ℕ → ℝ := fun n => if n = 1 then 1 else -1
  have hne1 : f ∘ (Subtype.val : ({n : ℕ | IsSquare n} \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) := by
    intro h
    have h4 : (4 : ℕ) ∈ ({n : ℕ | IsSquare n} \ {0} : Set ℕ) := ⟨⟨2, by decide⟩, by decide⟩
    have := congr_fun h ⟨4, h4⟩
    simp only [Function.comp_apply, f, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at this
    linarith
  have hne_neg1 : f ∘ (Subtype.val : ({n : ℕ | IsSquare n} \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1) := by
    intro h
    have h1 : (1 : ℕ) ∈ ({n : ℕ | IsSquare n} \ {0} : Set ℕ) := ⟨⟨1, by decide⟩, by decide⟩
    have := congr_fun h ⟨1, h1⟩
    simp only [Function.comp_apply, f, ↓reduceIte] at this
    linarith
  have hrange : Set.range f ⊆ {1, -1} := by
    rintro y ⟨n, rfl⟩
    dsimp only [f]; split_ifs <;> simp
  obtain ⟨S, hSne, hSsub, hSsum⟩ := hP f hne1 hne_neg1 hrange
  by_cases h1S : 1 ∈ S
  · -- Elementary bound: `∑_{k = 2}^{M} 1/k^2 ≤ 1/4 + ∑_{k=3}^M (1/(k-1) - 1/k) < 3/4 < 1`
    set S' := S.erase 1
    have hsum_eq : (1 : ℝ) = ∑ n ∈ S', (1 : ℝ) / (n : ℝ) := by
      have hsplit := Finset.add_sum_erase S (fun n => f n / (n : ℝ)) h1S
      have hf1 : f 1 / (1 : ℝ) = 1 := by simp [f]
      have hrest : ∑ n ∈ S', f n / (n : ℝ) = - ∑ n ∈ S', (1 : ℝ) / (n : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hne : n ≠ 1 := Finset.ne_of_mem_erase hn
        simp only [f, hne, ↓reduceIte, neg_div]
      linarith
    -- Every `n ∈ S'` is `k^2` for some `k ≥ 2`
    let K : Finset ℕ := S'.image Nat.sqrt
    have hK_ge2 : ∀ k ∈ K, 2 ≤ k := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      have hn_mem := hSsub (Finset.mem_of_mem_erase hn)
      have hn_ne1 : n ≠ 1 := Finset.ne_of_mem_erase hn
      have hn_ne0 : n ≠ 0 := hn_mem.2
      rcases hn_mem.1 with ⟨r, hr⟩
      have hr2 : 2 ≤ r := by
        rcases eq_or_ne r 0 with rfl | h0
        · simp at hr; exact absurd hr hn_ne0
        · rcases eq_or_ne r 1 with rfl | h1
          · simp at hr; exact absurd hr hn_ne1
          · omega
      have hsq : Nat.sqrt n = r := by rw [hr]; exact Nat.sqrt_eq r
      omega
    have hS'_eq : ∑ n ∈ S', (1 : ℝ) / (n : ℝ) = ∑ k ∈ K, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      dsimp only [K]
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn => ?_
        rcases (hSsub (Finset.mem_of_mem_erase hn)).1 with ⟨r, hr⟩
        have hsq : Nat.sqrt n = r := by rw [hr]; exact Nat.sqrt_eq r
        rw [hsq, hr]; push_cast; ring
      · intro a ha b hb hab
        rcases (hSsub (Finset.mem_of_mem_erase ha)).1 with ⟨ra, hra⟩
        rcases (hSsub (Finset.mem_of_mem_erase hb)).1 with ⟨rb, hrb⟩
        have ha' : Nat.sqrt a = ra := by rw [hra]; exact Nat.sqrt_eq ra
        have hb' : Nat.sqrt b = rb := by rw [hrb]; exact Nat.sqrt_eq rb
        rw [ha', hb'] at hab
        rw [hra, hrb, hab]
    -- Bound `∑ k ∈ K, 1/k^2 ≤ ∑ k ∈ Icc 2 M, 1/k^2 < 3/4`
    let M : ℕ := K.sup id + 2
    have hK_sub : K ⊆ Finset.Icc 2 M := by
      intro k hk
      rw [Finset.mem_Icc]
      refine ⟨hK_ge2 k hk, ?_⟩
      have := Finset.le_sup (f := id) hk
      dsimp only [id, M] at this ⊢; omega
    have hbound : ∑ k ∈ K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((k : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hK_sub fun _ _ _ => by positivity
    have htele : ∀ m : ℕ, 2 ≤ m → ∑ k ∈ Finset.Icc 2 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 3 / 4 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton]; norm_num
      | succ m hm ih =>
        rw [show Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ hm_pos.ne' (by positivity : ((m : ℝ) + 1) ≠ 0)]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have hM_ge2 : 2 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hlt1 : ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((k : ℝ) ^ 2) < 1 := by
      have := htele M hM_ge2
      have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
      linarith
    linarith
  · have hneg : ∑ n ∈ S, f n / (n : ℝ) < 0 := by
      refine Finset.sum_neg (fun n hn => ?_) hSne
      have hne1' : n ≠ 1 := fun h => h1S (h ▸ hn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hSsub hn).2)
      simp only [f, hne1', ↓reduceIte]
      exact div_neg_of_neg_of_pos (by norm_num) hn_pos
    linarith

end JSP000264
