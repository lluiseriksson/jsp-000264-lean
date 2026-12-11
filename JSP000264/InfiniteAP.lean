import JSP000264.Squares

open Filter Set Finset Nat Real
open scoped Real Nat

namespace JSP000264

/-! ### Elementary combinatorial and prime-product helpers for arithmetic progressions -/

/-- Greedy subset selection: if `w F ≥ U` and every `1 / b ≤ U - L`, there exists `S ⊆ F`
with `L ≤ w S ≤ U`. -/
lemma greedy_subset_interval {F : Finset ℕ} {L U : ℝ} (hL : 0 < L) (hLU : L < U)
    (hsmall : ∀ b ∈ F, 0 < b ∧ (1 : ℝ) / (b : ℝ) ≤ U - L) (hwF : U ≤ w F) :
    ∃ S : Finset ℕ, S ⊆ F ∧ L ≤ w S ∧ w S ≤ U := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp [w] at hwF; linarith
  | @insert a s ha ih =>
    have hsmall_s : ∀ b ∈ s, 0 < b ∧ (1 : ℝ) / (b : ℝ) ≤ U - L :=
      fun b hb => hsmall b (Finset.mem_insert_of_mem hb)
    by_cases hsU : U ≤ w s
    · obtain ⟨S, hSs, hSL, hSU⟩ := ih hsmall_s hsU
      exact ⟨S, Finset.Subset.trans hSs (Finset.subset_insert a s), hSL, hSU⟩
    · push Not at hsU
      by_cases hsL : L ≤ w s
      · exact ⟨s, Finset.subset_insert a s, hsL, hsU.le⟩
      · push Not at hsL
        have ha_small := (hsmall a (Finset.mem_insert_self a s)).2
        have hins_w : w (insert a s) = (1 : ℝ) / (a : ℝ) + w s := by
          unfold w; exact Finset.sum_insert ha
        exact ⟨insert a s, Finset.Subset.rfl, by linarith, by linarith⟩

/-- Elementary product lower bound: `1 + ∑_{i ∈ s} f i ≤ ∏_{i ∈ s} (1 + f i)` for `f ≥ 0`. -/
lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg hft
    have h1 := ih hft
    have h2 : (1 + f a) * (1 + ∑ i ∈ t, f i) ≤ (1 + f a) * ∏ i ∈ t, (1 + f i) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith

/-- Elementary lower bound on `k`-subset reciprocal products:
if every `p ∈ S` satisfies `M ≤ p` (`0 < M`) and `0 ≤ w S - k / M`, then
`(w S - k / M)^k / k! ≤ ∑_{T ∈ S.powersetCard k} 1 / (∏ p ∈ T, p)`. -/
lemma sum_powersetCard_inv_prod_ge (S : Finset ℕ) {M : ℕ} (hM : 0 < M)
    (hS : ∀ p ∈ S, M ≤ p) :
    ∀ k : ℕ, 0 ≤ w S - (k : ℝ) / (M : ℝ) →
      (w S - (k : ℝ) / (M : ℝ)) ^ k / (k.factorial : ℝ) ≤
        ∑ T ∈ S.powersetCard k, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _; simp
  | succ k ih =>
    intro hnn
    have hnn_k : 0 ≤ w S - (k : ℝ) / (M : ℝ) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hle : (k : ℝ) / (M : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hM_pos.le
      linarith
    have hih := ih hnn_k
    -- Double-count pairs `(U, p)` with `U ∈ S.powersetCard k` and `p ∈ S \ U`!
    have hdouble : ((k + 1 : ℕ) : ℝ) *
          ∑ T ∈ S.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) =
        ∑ U ∈ S.powersetCard k,
          ((1 : ℝ) / ((∏ p ∈ U, p : ℕ) : ℝ)) * ∑ p ∈ S \ U, (1 : ℝ) / (p : ℝ) := by
      -- First rewrite LHS as `∑ T ∈ powersetCard (k+1), ∑ p ∈ T, 1 / ∏ T`
      have hlhs : ((k + 1 : ℕ) : ℝ) *
            ∑ T ∈ S.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) =
          ∑ T ∈ S.powersetCard (k + 1), ∑ _p ∈ T, (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hT).2]
      rw [hlhs]
      have hsL : ∑ T ∈ S.powersetCard (k + 1), ∑ _p ∈ T, (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ) =
          ∑ x ∈ (S.powersetCard (k + 1)).sigma (fun T => T), (1 : ℝ) / ((∏ q ∈ x.1, q : ℕ) : ℝ) :=
        Finset.sum_sigma' (S.powersetCard (k + 1)) (fun T => T) (fun T _ => (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ))
      have hsR : ∑ U ∈ S.powersetCard k, ((1 : ℝ) / ((∏ p ∈ U, p : ℕ) : ℝ)) * ∑ p ∈ S \ U, (1 : ℝ) / (p : ℝ) =
          ∑ x ∈ (S.powersetCard k).sigma (fun U => S \ U),
            ((1 : ℝ) / ((∏ p ∈ x.1, p : ℕ) : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_sigma' (S.powersetCard k) (fun U => S \ U)
          (fun U p => ((1 : ℝ) / ((∏ q ∈ U, q : ℕ) : ℝ)) * ((1 : ℝ) / (p : ℝ)))
      rw [hsL, hsR]
      symm
      refine Finset.sum_bij (fun x _ => ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hx ⊢
        refine ⟨⟨Finset.insert_subset hx.2.1 hx.1.1, ?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hx.2.2, hx.1.2]
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_sigma, Finset.mem_sdiff] at hx1 hx2
        have hq : x1.2 = x2.2 := by have := congr_arg Sigma.snd heq; simpa using this
        have hins : insert x1.2 x1.1 = insert x2.2 x2.1 := by have := congr_arg Sigma.fst heq; simpa using this
        have hU : x1.1 = x2.1 := by
          rw [← Finset.erase_insert hx1.2.2, ← Finset.erase_insert hx2.2.2, hins, hq]
        exact Sigma.ext hU (heq_of_eq hq)
      · intro y hy
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy
        refine ⟨⟨y.1.erase y.2, y.2⟩, ?_, Sigma.ext (Finset.insert_erase hy.2) HEq.rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
        exact ⟨⟨Finset.Subset.trans (Finset.erase_subset _ _) hy.1.1, by
          rw [Finset.card_erase_of_mem hy.2, hy.1.2]; omega⟩,
          ⟨hy.1.1 hy.2, Finset.notMem_erase _ _⟩⟩
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_sdiff] at hx
        rw [Finset.prod_insert hx.2.2, Nat.cast_mul]
        ring
    -- Lower bound `∑ p ∈ S \ U, 1 / p ≥ w S - (k + 1) / M` for every `U ∈ S.powersetCard k`
    have hinner : ∀ U ∈ S.powersetCard k,
        w S - ((k + 1 : ℕ) : ℝ) / (M : ℝ) ≤ ∑ p ∈ S \ U, (1 : ℝ) / (p : ℝ) := by
      intro U hU
      have ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
      have hwU : w U ≤ (k : ℝ) / (M : ℝ) := by
        unfold w
        calc ∑ p ∈ U, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ U, (1 : ℝ) / (M : ℝ) := Finset.sum_le_sum fun p hp =>
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hS p (hUsub hp))
          _ = (k : ℝ) / (M : ℝ) := by rw [Finset.sum_const, hUcard, nsmul_eq_mul]; ring
      have hsdiff : ∑ p ∈ S \ U, (1 : ℝ) / (p : ℝ) = w S - w U := w_sdiff hUsub
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hle : (k : ℝ) / (M : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hM_pos.le
      linarith
    have hstep : (w S - ((k + 1 : ℕ) : ℝ) / (M : ℝ)) *
          ∑ U ∈ S.powersetCard k, (1 : ℝ) / ((∏ p ∈ U, p : ℕ) : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) *
          ∑ T ∈ S.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      rw [hdouble, Finset.mul_sum]
      refine Finset.sum_le_sum fun U hU => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hinner U hU) (by positivity)
    have hih2 : (w S - ((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ k / (k.factorial : ℝ) ≤
        ∑ U ∈ S.powersetCard k, (1 : ℝ) / ((∏ p ∈ U, p : ℕ) : ℝ) := by
      refine le_trans ?_ hih
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn ?_ k) (Nat.cast_nonneg _)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hle : (k : ℝ) / (M : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hM_pos.le
      linarith
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1)))]
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    rw [hfac]
    have hmul := mul_le_mul_of_nonneg_left hih2 hnn
    have hmul2 : (w S - ((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (k + 1) / (k.factorial : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * ∑ T ∈ S.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      have : (w S - ((k + 1 : ℕ) : ℝ) / (M : ℝ)) *
          ((w S - ((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ k / (k.factorial : ℝ)) =
          (w S - ((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (k + 1) / (k.factorial : ℝ) := by
        rw [_root_.pow_succ']; ring
      linarith
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfinal := (div_le_iff₀ hfac_pos).mp hmul2
    linarith

/-- Lower bound on prime reciprocals across `R` dyadic doubling blocks `(2^a, 2^(a * 2^R)]`. -/
lemma sum_recip_primes_block_ge {a R M : ℕ} (ha : 12 ≤ a) (hM : 2 ^ (a * 2 ^ R) ≤ M) :
    (R : ℝ) / 40 ≤ ∑ p ∈ (Finset.Ioc (2 ^ a) M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  -- Disjoint union of `(2^j, 2^(j+1)]` for `j ∈ Ico a (a * 2^R)`
  let J := Finset.Ico a (a * 2 ^ R)
  let I : ℕ → Finset ℕ := fun j => (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter Nat.Prime
  have hdisj : Set.PairwiseDisjoint (↑J : Set ℕ) I := by
    intro j1 _ j2 _ hne
    show Disjoint (I j1) (I j2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ j1 ≤ 2 ^ j2 := by
        rw [← _root_.pow_succ']; exact Nat.pow_le_pow_right two_pos hlt
      omega
    · have : 2 * 2 ^ j2 ≤ 2 ^ j1 := by
        rw [← _root_.pow_succ']; exact Nat.pow_le_pow_right two_pos hgt
      omega
  have hsub : J.biUnion I ⊆ (Finset.Ioc (2 ^ a) M).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
    rw [Finset.mem_Ico] at hj
    have ⟨hpIoc, hp_pr⟩ := Finset.mem_filter.mp hpj
    rw [Finset.mem_Ioc] at hpIoc
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp_pr⟩
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right two_pos hj.1) hpIoc.1
    · have h2j : 2 * 2 ^ j ≤ 2 ^ (a * 2 ^ R) := by
        rw [← _root_.pow_succ']; exact Nat.pow_le_pow_right two_pos hj.2
      exact le_trans hpIoc.2 (le_trans h2j hM)
  have hsum1 : ∑ j ∈ J, ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Ioc (2 ^ a) M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hterm : ∀ j ∈ J, (1 : ℝ) / (20 * (j : ℝ)) ≤ ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h2j : 4096 ≤ 2 ^ j := le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right two_pos (by omega))
    have h1 := sum_recip_primes_Ioc_ge h2j
    have hlog : Real.log ((2 ^ j : ℕ) : ℝ) ≤ (j : ℝ) := by
      push_cast; rw [Real.log_pow]
      have h2 := Real.log_two_lt_d9
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    have hlog_pos : 0 < Real.log ((2 ^ j : ℕ) : ℝ) := Real.log_pos (by norm_cast; omega)
    have h2 : (1 : ℝ) / (20 * (j : ℝ)) ≤ 1 / (20 * Real.log ((2 ^ j : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact le_trans h2 h1
  -- Bound `∑ j ∈ Ico a (a * 2^R), 1 / (20 * j) ≥ R / 40` by induction on `R`!
  have hharm : ∀ r : ℕ, (r : ℝ) / 40 ≤ ∑ j ∈ Finset.Ico a (a * 2 ^ r), (1 : ℝ) / (20 * (j : ℝ)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      have hsplit : Finset.Ico a (a * 2 ^ (r + 1)) =
          Finset.Ico a (a * 2 ^ r) ∪ Finset.Ico (a * 2 ^ r) (a * 2 ^ (r + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]
        have h1 : a ≤ a * 2 ^ r := Nat.le_mul_of_pos_right a (pow_pos two_pos r)
        have h2 : a * 2 ^ r ≤ a * 2 ^ (r + 1) :=
          Nat.mul_le_mul_left a (Nat.pow_le_pow_right two_pos (Nat.le_succ r))
        omega
      have hdisj_r : Disjoint (Finset.Ico a (a * 2 ^ r)) (Finset.Ico (a * 2 ^ r) (a * 2 ^ (r + 1))) := by
        rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj_r]
      have hblock : (1 : ℝ) / 40 ≤ ∑ j ∈ Finset.Ico (a * 2 ^ r) (a * 2 ^ (r + 1)), (1 : ℝ) / (20 * (j : ℝ)) := by
        have hle_j : ∀ j ∈ Finset.Ico (a * 2 ^ r) (a * 2 ^ (r + 1)),
            (1 : ℝ) / (20 * ((a * 2 ^ (r + 1) : ℕ) : ℝ)) ≤ (1 : ℝ) / (20 * (j : ℝ)) := by
          intro j hj; rw [Finset.mem_Ico] at hj
          have hj_pos : 0 < j := lt_of_lt_of_le (Nat.mul_pos (by omega) (pow_pos two_pos r)) hj.1
          have hj_r : (j : ℝ) ≤ ((a * 2 ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast hj.2.le
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hcard : (Finset.Ico (a * 2 ^ r) (a * 2 ^ (r + 1))).card = a * 2 ^ r := by
          rw [Nat.card_Ico, pow_succ, ← mul_assoc, mul_two, Nat.add_sub_cancel]
        calc (1 : ℝ) / 40
            = ((a * 2 ^ r : ℕ) : ℝ) * ((1 : ℝ) / (20 * ((a * 2 ^ (r + 1) : ℕ) : ℝ))) := by
              rw [pow_succ]; push_cast
              have ha_ne : (a : ℝ) ≠ 0 := by positivity
              have h2r_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
              field_simp [ha_ne, h2r_ne]; ring
          _ = ∑ _j ∈ Finset.Ico (a * 2 ^ r) (a * 2 ^ (r + 1)),
                (1 : ℝ) / (20 * ((a * 2 ^ (r + 1) : ℕ) : ℝ)) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.Ico (a * 2 ^ r) (a * 2 ^ (r + 1)), (1 : ℝ) / (20 * (j : ℝ)) :=
              Finset.sum_le_sum hle_j
      have hcast : ((r + 1 : ℕ) : ℝ) / 40 = (r : ℝ) / 40 + 1 / 40 := by push_cast; ring
      linarith
  exact le_trans (hharm R) (le_trans (Finset.sum_le_sum hterm) hsum1)

/-- Lower bound on prime reciprocals in `(Nat.sqrt N, N]` for `N ≥ 2 ^ 30`: at least `1 / 60`. -/
lemma sum_recip_primes_sqrt_ge {N : ℕ} (hN : 2 ^ 30 ≤ N) :
    (1 : ℝ) / 60 ≤ ∑ p ∈ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  let L := Nat.log 2 (Nat.sqrt N) + 1
  let U := Nat.log 2 N
  have hU_ge : 30 ≤ U := Nat.le_log_of_pow_le (by omega) hN
  have h2U_le : 2 ^ U ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt_2U1 : N < 2 ^ (U + 1) := Nat.lt_pow_succ_log_self (by omega) N
  have hsqrt_lt_2L : Nat.sqrt N < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) (Nat.sqrt N)
  have h2L1_le_sqrt : 2 ^ (L - 1) ≤ Nat.sqrt N := by
    have hsq_pos : Nat.sqrt N ≠ 0 := by
      have : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
      omega
    exact Nat.pow_log_le_self 2 hsq_pos
  have h2L2_le_U : 2 * (L - 1) ≤ U := by
    have h1 : (2 ^ (L - 1)) ^ 2 ≤ N := le_trans (Nat.pow_le_pow_left h2L1_le_sqrt 2) (by simpa [sq] using Nat.sqrt_le N)
    rw [← pow_mul, mul_comm] at h1
    exact Nat.le_log_of_pow_le (by omega) h1
  have hL_ge : 12 ≤ L := by
    have h1 : 2 ^ 15 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      calc 2 ^ 15 * 2 ^ 15 = 2 ^ 30 := by norm_num
        _ ≤ N := hN)
    have h2 : 15 ≤ Nat.log 2 (Nat.sqrt N) := Nat.le_log_of_pow_le (by omega) h1
    omega
  have hUL_ge : U ≤ 3 * (U - L) := by omega
  let J := Finset.Ico L U
  let I : ℕ → Finset ℕ := fun j => (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter Nat.Prime
  have hdisj : Set.PairwiseDisjoint (↑J : Set ℕ) I := by
    intro j1 _ j2 _ hne
    show Disjoint (I j1) (I j2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ j1 ≤ 2 ^ j2 := by rw [← _root_.pow_succ']; exact Nat.pow_le_pow_right two_pos hlt
      omega
    · have : 2 * 2 ^ j2 ≤ 2 ^ j1 := by rw [← _root_.pow_succ']; exact Nat.pow_le_pow_right two_pos hgt
      omega
  have hsub : J.biUnion I ⊆ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
    rw [Finset.mem_Ico] at hj
    have ⟨hpIoc, hp_pr⟩ := Finset.mem_filter.mp hpj
    rw [Finset.mem_Ioc] at hpIoc
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp_pr⟩
    · exact lt_of_lt_of_le hsqrt_lt_2L (le_trans (Nat.pow_le_pow_right two_pos hj.1) hpIoc.1.le)
    · have : 2 * 2 ^ j ≤ 2 ^ U := by rw [← _root_.pow_succ']; exact Nat.pow_le_pow_right two_pos hj.2
      exact le_trans hpIoc.2 (le_trans this h2U_le)
  have hsum1 : ∑ j ∈ J, ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hterm : ∀ j ∈ J, (1 : ℝ) / (20 * (U : ℝ)) ≤ ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h2j : 4096 ≤ 2 ^ j := le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right two_pos (by omega))
    have h1 := sum_recip_primes_Ioc_ge h2j
    have hlog : Real.log ((2 ^ j : ℕ) : ℝ) ≤ (U : ℝ) := by
      push_cast; rw [Real.log_pow]
      have h2 := Real.log_two_lt_d9
      have hjU : (j : ℝ) ≤ (U : ℝ) := by exact_mod_cast hj.2.le
      nlinarith
    have hlog_pos : 0 < Real.log ((2 ^ j : ℕ) : ℝ) := Real.log_pos (by norm_cast; omega)
    have h2 : (1 : ℝ) / (20 * (U : ℝ)) ≤ 1 / (20 * Real.log ((2 ^ j : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact le_trans h2 h1
  have hJ_card : J.card = U - L := Nat.card_Ico L U
  have hU_pos : (0 : ℝ) < (U : ℝ) := by positivity
  calc (1 : ℝ) / 60
      ≤ ((U - L : ℕ) : ℝ) * ((1 : ℝ) / (20 * (U : ℝ))) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        have : (U : ℝ) ≤ 3 * ((U - L : ℕ) : ℝ) := by exact_mod_cast hUL_ge
        linarith
    _ = ∑ _j ∈ J, (1 : ℝ) / (20 * (U : ℝ)) := by rw [Finset.sum_const, hJ_card, nsmul_eq_mul]
    _ ≤ ∑ j ∈ J, ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := hsum1

/-- Partition of `w S` by residues modulo `d > 0` (isolated to avoid `whnf` unfolding of `S`). -/
lemma w_sum_filter_mod (S : Finset ℕ) (d : ℕ) (hd : 0 < d) :
    ∑ a ∈ Finset.range d, w (S.filter (fun v => v % d = a)) = w S := by
  unfold w
  rw [← Finset.sum_biUnion]
  · congr 1; ext v
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hv, _⟩ => hv, fun hv => ⟨v % d, Nat.mod_lt v hd, hv, rfl⟩⟩
  · intro a1 _ a2 _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]; intro v h1 h2
    rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)

/-- Elementwise properties (smoothness, lower bound `> N^(2e)`, upper bound `≤ 4 * (2^(N-1)*N)^e`,
and factorial divisibility `∣ ((N^e)^2)!`) for `c_star * (∏ U) * (∏ T)` in `exists_B_tail_modEq_one`. -/
lemma bTail_elem_props {N e c_star : ℕ} (he2 : 2 ≤ e) (hN_4096 : 4096 ≤ N)
    (hN_4e : (4 * e + 10) ^ 4 + 100 ≤ N)
    (hc_pos : 0 < c_star) (hc_le_N : c_star ≤ N) (hc_smooth : IsSmooth N c_star)
    {U T : Finset ℕ}
    (hU : ∀ p ∈ U, p.Prime ∧ p ≤ Nat.sqrt N)
    (hT : ∀ p ∈ T, p.Prime ∧ Nat.sqrt N < p ∧ p ≤ N)
    (hT_card : T.card = 4 * e) :
    IsSmooth N (c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q))) ∧
    N ^ (2 * e) < c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q)) ∧
    c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q)) ≤ 4 * (2 ^ (N - 1) * N) ^ e ∧
    c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q)) ∣ ((N ^ e) ^ 2).factorial := by
  have hU_pos : 0 < ∏ q ∈ U, q := Finset.prod_pos fun q hq => (hU q hq).1.pos
  have hT_gt : N ^ (2 * e) < ∏ q ∈ T, q := by
    have h1 : (Nat.sqrt N + 1) ^ (4 * e) ≤ ∏ q ∈ T, q := by
      calc (Nat.sqrt N + 1) ^ (4 * e) = ∏ _q ∈ T, (Nat.sqrt N + 1) := by rw [Finset.prod_const, hT_card]
        _ ≤ ∏ q ∈ T, q := Finset.prod_le_prod fun q hq => (hT q hq).2.1
    have h2 : N < (Nat.sqrt N + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
    have h3 : N ^ (2 * e) < ((Nat.sqrt N + 1) ^ 2) ^ (2 * e) :=
      Nat.pow_lt_pow_left h2 (by omega)
    rw [← pow_mul, show 2 * (2 * e) = 4 * e by ring] at h3
    omega
  have hb_gt : N ^ (2 * e) < c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q)) := by
    calc N ^ (2 * e) < ∏ q ∈ T, q := hT_gt
      _ ≤ (∏ q ∈ U, q) * (∏ q ∈ T, q) := Nat.le_mul_of_pos_left _ hU_pos
      _ ≤ c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q)) := Nat.le_mul_of_pos_left _ hc_pos
  have hb_smooth : IsSmooth N (c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q))) := by
    have hU_sm : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ Nat.sqrt N) → IsSmooth N (∏ q ∈ S, q) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => intro _; exact isSmooth_one N
      | cons p s hps ih =>
        intro hSsub
        rw [Finset.prod_cons]
        refine isSmooth_mul ?_ (ih fun x hx => hSsub x (Finset.mem_cons_of_mem hx))
        have hp_mem := hSsub p (Finset.mem_cons_self p s)
        intro r hr hrp
        have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp_mem.1).mp hrp
        have hsq_le : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
        omega
    have hT_sm : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Nat.sqrt N < p ∧ p ≤ N) → IsSmooth N (∏ q ∈ S, q) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => intro _; exact isSmooth_one N
      | cons p s hps ih =>
        intro hSsub
        rw [Finset.prod_cons]
        refine isSmooth_mul ?_ (ih fun x hx => hSsub x (Finset.mem_cons_of_mem hx))
        have hp_mem := hSsub p (Finset.mem_cons_self p s)
        intro r hr hrp
        have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp_mem.1).mp hrp
        omega
    exact isSmooth_mul hc_smooth (isSmooth_mul (hU_sm U hU) (hT_sm T hT))
  have hb_le_2N : c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q)) ≤ 2 ^ N := by
    have hU_le : ∏ q ∈ U, q ≤ 4 ^ Nat.sqrt N := by
      refine le_trans ?_ (primorial_le_four_pow (Nat.sqrt N))
      unfold primorial
      refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
      intro p hp
      have hp' := hU p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp'.1⟩
    have hT_le : ∏ q ∈ T, q ≤ N ^ (4 * e) := by
      calc ∏ q ∈ T, q ≤ ∏ _q ∈ T, N := Finset.prod_le_prod fun q hq => (hT q hq).2.2
        _ = N ^ (4 * e) := by rw [Finset.prod_const, hT_card]
    have h4sq_eq : 4 ^ Nat.sqrt N = 2 ^ (2 * Nat.sqrt N) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hN_le_2sq : N ≤ 2 ^ Nat.sqrt N := by
      have hsq_ge : 20 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
      have hpow_ge : ∀ m : ℕ, 20 ≤ m → 4 * m ^ 2 ≤ 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ k hk ihk =>
          rw [_root_.pow_succ' 2 k]
          have : 4 * (k + 1) ^ 2 ≤ 2 * (4 * k ^ 2) := by nlinarith
          omega
      exact le_trans (le_four_mul_sqrt_sq (by omega : 4 ≤ N)) (hpow_ge (Nat.sqrt N) hsq_ge)
    have h4e_le : (4 * e + 3) * Nat.sqrt N ≤ N := by
      have hsq_ge : (4 * e + 10) ^ 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
        calc (4 * e + 10) ^ 2 * (4 * e + 10) ^ 2 = (4 * e + 10) ^ 4 := by ring
          _ ≤ N := by omega)
      have hle_sq : 4 * e + 3 ≤ Nat.sqrt N :=
        le_trans (by omega : 4 * e + 3 ≤ 4 * e + 10)
          (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) (4 * e + 10)) hsq_ge)
      exact le_trans (Nat.mul_le_mul_right _ hle_sq) (Nat.sqrt_le N)
    calc c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q))
        ≤ N * (4 ^ Nat.sqrt N * N ^ (4 * e)) :=
          Nat.mul_le_mul hc_le_N (Nat.mul_le_mul hU_le hT_le)
      _ = 2 ^ (2 * Nat.sqrt N) * N ^ (4 * e + 1) := by rw [h4sq_eq, _root_.pow_succ']; ring
      _ ≤ 2 ^ (2 * Nat.sqrt N) * (2 ^ Nat.sqrt N) ^ (4 * e + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_le_2sq _)
      _ = 2 ^ ((4 * e + 3) * Nat.sqrt N) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ N := Nat.pow_le_pow_right two_pos h4e_le
  have hb_le_z : c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q)) ≤ 4 * (2 ^ (N - 1) * N) ^ e := by
    have h2N_le : 2 ^ N ≤ 4 * (2 ^ (N - 1) * N) ^ e := by
      have h1 : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← _root_.pow_succ', show N - 1 + 1 = N by omega]
      have h2 : 2 ^ (N - 1) ≤ (2 ^ (N - 1) * N) ^ e :=
        le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_self_pow (by omega) _)
      omega
    exact le_trans hb_le_2N h2N_le
  have hb_dvd : c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q)) ∣ ((N ^ e) ^ 2).factorial := by
    have h1 : c_star * ((∏ q ∈ U, q) * (∏ q ∈ T, q)) ∣ (N ^ 4).factorial :=
      smooth_dvd_factorial (by omega) hb_smooth hb_le_2N (Nat.le_self_pow (by decide : 3 ≠ 0) N)
    have hN4_le : N ^ 4 ≤ (N ^ e) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    exact dvd_trans h1 (Nat.factorial_dvd_factorial hN4_le)
  exact ⟨hb_smooth, hb_gt, hb_le_z, hb_dvd⟩

/-! ### Construction of `N`-smooth `B_tail ⊆ A_d ∩ (N^(2e), z)` with `w(B_tail) ∈ [3/4, 4/5]` -/

/-- For any `d ≥ 1` with `e = 2 * Nat.totient d`, for all sufficiently large `N`,
there exists a finite `N`-smooth set `B_tail` of integers `≡ 1 [MOD d]` lying strictly above
`N ^ (2 * e)`, bounded by `4 * (2 ^ (N - 1) * N) ^ e`, dividing `((N ^ e) ^ 2)!`, with
`3 / 4 ≤ w B_tail ≤ 4 / 5`. -/
lemma exists_B_tail_modEq_one (d : ℕ) (hd : 0 < d) :
    let e := 2 * Nat.totient d
    ∃ N_B : ℕ, 4096 ≤ N_B ∧ ∀ N : ℕ, N_B ≤ N →
      ∃ B_tail : Finset ℕ,
        (∀ b ∈ B_tail, 1 ≤ b ∧ b ≡ 1 [MOD d]) ∧
        (∀ b ∈ B_tail, IsSmooth N b) ∧
        (∀ b ∈ B_tail, N ^ (2 * e) < b) ∧
        (∀ b ∈ B_tail, b ≤ 4 * (2 ^ (N - 1) * N) ^ e) ∧
        (∀ b ∈ B_tail, b ∣ ((N ^ e) ^ 2).factorial) ∧
        (3 / 4 : ℝ) ≤ w B_tail ∧ w B_tail ≤ 4 / 5 := by
  intro e
  have hphi_pos : 0 < Nat.totient d := Nat.totient_pos.mpr hd
  have he2 : 2 ≤ e := by dsimp only [e]; omega
  let c_hi : ℝ := (1 / 120 : ℝ) ^ (4 * e) / ((4 * e).factorial : ℝ)
  have hc_hi_pos : 0 < c_hi := by positivity
  obtain ⟨R, hR_ge⟩ : ∃ R : ℕ, 40 * (d : ℝ) * (d : ℝ) ^ e / c_hi ≤ (R : ℝ) :=
    ⟨Nat.ceil (40 * (d : ℝ) * (d : ℝ) ^ e / c_hi) + 40,
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_add_right _ 40))⟩
  let a0 : ℕ := max 12 (Nat.log 2 (max 4096 d) + 1)
  obtain ⟨N_B, hNB_230, hNB_lo, hNB_480, hNB_de, hNB_4e⟩ : ∃ N_B : ℕ,
      2 ^ 30 ≤ N_B ∧ (2 ^ (a0 * 2 ^ R)) ^ 2 + 1 ≤ N_B ∧
      (480 * e + d + 10) ^ 2 ≤ N_B ∧ d ^ e + 100 ≤ N_B ∧ (4 * e + 10) ^ 4 + 100 ≤ N_B :=
    ⟨max (max (2 ^ 30) ((2 ^ (a0 * 2 ^ R)) ^ 2 + 1))
        (max ((480 * e + d + 10) ^ 2) (max (d ^ e + 100) ((4 * e + 10) ^ 4 + 100))),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  refine ⟨N_B, le_trans (by decide : 4096 ≤ 2 ^ 30) hNB_230, ?_⟩
  intro N hN
  have hN_230 : 2 ^ 30 ≤ N := le_trans hNB_230 hN
  have hN_4096 : 4096 ≤ N := le_trans (by decide) hN_230
  have hN_sqrt_lo : 2 ^ (a0 * 2 ^ R) ≤ Nat.sqrt N := by
    have h1 : (2 ^ (a0 * 2 ^ R)) ^ 2 ≤ N := le_trans (Nat.le_succ _) (le_trans hNB_lo hN)
    exact Nat.le_sqrt.mpr (by simpa [sq] using h1)
  have hN_sqrt_480 : 480 * e + d + 10 ≤ Nat.sqrt N := by
    have h1 : (480 * e + d + 10) ^ 2 ≤ N := le_trans hNB_480 hN
    exact Nat.le_sqrt.mpr (by simpa [sq] using h1)
  have hN_de : d ^ e + 100 ≤ N := le_trans hNB_de hN
  have hN_4e : (4 * e + 10) ^ 4 + 100 ≤ N := le_trans hNB_4e hN
  -- Define `P_lo` and `P_hi`
  let P_lo : Finset ℕ := (Finset.Ioc (2 ^ a0) (Nat.sqrt N)).filter Nat.Prime
  let P_hi : Finset ℕ := (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime
  have hd_lt_2a0 : d < 2 ^ a0 := by
    have h1 : Nat.log 2 (max 4096 d) + 1 ≤ a0 := le_max_right _ _
    have h2 : max 4096 d < 2 ^ (Nat.log 2 (max 4096 d) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) _
    have h3 : 2 ^ (Nat.log 2 (max 4096 d) + 1) ≤ 2 ^ a0 := Nat.pow_le_pow_right two_pos h1
    omega
  have hP_disj : Disjoint P_lo P_hi := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have h1' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  -- `∏_{p ∈ P_lo} (1 + 1 / p) ≥ R / 40`
  have hPlo_prod : (R : ℝ) / 40 ≤ ∏ p ∈ P_lo, (1 + (1 : ℝ) / (p : ℝ)) := by
    have h1 := sum_recip_primes_block_ge (a := a0) (R := R) (M := Nat.sqrt N) (le_max_left _ _) hN_sqrt_lo
    have h2 := one_add_sum_le_prod_one_add P_lo (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
    linarith
  -- `∑_{T ∈ P_hi.powersetCard (4 * e)} 1 / ∏ T ≥ c_hi`
  let S_hi := P_hi.powersetCard (4 * e)
  have hShi_sum : c_hi ≤ ∑ T ∈ S_hi, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    have hw_hi : (1 : ℝ) / 60 ≤ w P_hi := sum_recip_primes_sqrt_ge hN_230
    have hsub_ge : (1 : ℝ) / 120 ≤ w P_hi - ((4 * e : ℕ) : ℝ) / (Nat.sqrt N : ℝ) := by
      have hsq_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := by positivity
      have hle : ((4 * e : ℕ) : ℝ) / (Nat.sqrt N : ℝ) ≤ 1 / 120 := by
        rw [div_le_div_iff₀ hsq_pos (by norm_num)]
        have : (480 * e : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast (by omega : 480 * e ≤ Nat.sqrt N)
        push_cast; linarith
      linarith
    have h1 := sum_powersetCard_inv_prod_ge P_hi (M := Nat.sqrt N) (by omega)
      (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le) (4 * e) (by linarith)
    have h2 : c_hi ≤ (w P_hi - ((4 * e : ℕ) : ℝ) / (Nat.sqrt N : ℝ)) ^ (4 * e) / ((4 * e).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hsub_ge (4 * e)) (Nat.cast_nonneg _)
    exact le_trans h2 h1
  -- Form `ProdSet := (P_lo.powerset ×ˢ S_hi).image (fun p => (∏ q ∈ p.1, q) * (∏ q ∈ p.2, q))`
  let fProd : Finset ℕ × Finset ℕ → ℕ := fun p => (∏ q ∈ p.1, q) * (∏ q ∈ p.2, q)
  have hinj_prod : Set.InjOn fProd ((P_lo.powerset ×ˢ S_hi : Finset _) : Set _) := by
    rintro ⟨U1, T1⟩ h1 ⟨U2, T2⟩ h2 heq
    simp only [S_hi, Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powersetCard] at h1 h2
    dsimp only [fProd] at heq
    have hd1 : Disjoint U1 T1 := Disjoint.mono h1.1 h1.2.1 hP_disj
    have hd2 : Disjoint U2 T2 := Disjoint.mono h2.1 h2.2.1 hP_disj
    rw [← Finset.prod_union hd1, ← Finset.prod_union hd2] at heq
    have hUeq : U1 ∪ T1 = U2 ∪ T2 := by
      refine prod_coprime_inj (Q := P_lo ∪ P_hi) ?_ ?_
        (Finset.mem_powerset.mpr (Finset.union_subset_union h1.1 h1.2.1))
        (Finset.mem_powerset.mpr (Finset.union_subset_union h2.1 h2.2.1)) heq
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp <;> exact (Finset.mem_filter.mp hp).2.one_lt
      · intro p1 hp1 p2 hp2 hne
        have hp1' : p1.Prime := by rcases Finset.mem_union.mp hp1 with h | h <;> exact (Finset.mem_filter.mp h).2
        have hp2' : p2.Prime := by rcases Finset.mem_union.mp hp2 with h | h <;> exact (Finset.mem_filter.mp h).2
        exact (Nat.coprime_primes hp1' hp2').mpr hne
    have hU : U1 = U2 := by
      ext p; constructor <;> intro hp
      · have hmem : p ∈ U2 ∪ T2 := hUeq ▸ Finset.mem_union_left T1 hp
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exact absurd (h2.2.1 h) (Finset.disjoint_left.mp hP_disj (h1.1 hp))
      · have hmem : p ∈ U1 ∪ T1 := hUeq.symm ▸ Finset.mem_union_left T2 hp
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exact absurd (h1.2.1 h) (Finset.disjoint_left.mp hP_disj (h2.1 hp))
    have hT : T1 = T2 := by
      ext p; constructor <;> intro hp
      · have hmem : p ∈ U2 ∪ T2 := hUeq ▸ Finset.mem_union_right U1 hp
        rcases Finset.mem_union.mp hmem with h | h
        · exact absurd (h1.2.1 hp) (Finset.disjoint_left.mp hP_disj (h2.1 h))
        · exact h
      · have hmem : p ∈ U1 ∪ T1 := hUeq.symm ▸ Finset.mem_union_right U2 hp
        rcases Finset.mem_union.mp hmem with h | h
        · exact absurd (h2.2.1 hp) (Finset.disjoint_left.mp hP_disj (h1.1 h))
        · exact h
    exact Prod.ext hU hT
  obtain ⟨ProdSet, hProdSet_mem, hw_ProdSet⟩ : ∃ ProdSet : Finset ℕ,
      (∀ v ∈ ProdSet, ∃ U T : Finset ℕ, U ⊆ P_lo ∧ T ⊆ P_hi ∧ T.card = 4 * e ∧
        (∏ q ∈ U, q) * (∏ q ∈ T, q) = v) ∧
      (R : ℝ) / 40 * c_hi ≤ w ProdSet := by
    refine ⟨(P_lo.powerset ×ˢ S_hi).image fProd, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨U, T⟩, hUT, rfl⟩
      dsimp only [S_hi] at hUT
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powersetCard] at hUT
      exact ⟨U, T, hUT.1, hUT.2.1, hUT.2.2, rfl⟩
    · have heq_w : w ((P_lo.powerset ×ˢ S_hi).image fProd) =
          (∏ p ∈ P_lo, (1 + (1 : ℝ) / (p : ℝ))) *
          (∑ T ∈ S_hi, (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)) := by
        unfold w
        rw [Finset.sum_image (fun a ha b hb h => hinj_prod ha hb h), Finset.sum_product,
            Finset.prod_one_add, Finset.sum_mul]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        dsimp only [fProd]
        rw [Nat.cast_mul, ← one_div_mul_one_div, Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
      rw [heq_w]
      exact mul_le_mul hPlo_prod hShi_sum hc_hi_pos.le
        (le_trans (div_nonneg (Nat.cast_nonneg R) (by norm_num)) hPlo_prod)
  -- Pigeonhole over residue classes `a ∈ Finset.range d`!
  have hpart : ∑ a ∈ Finset.range d, w (ProdSet.filter (fun v => v % d = a)) = w ProdSet :=
    w_sum_filter_mod ProdSet d hd
  have hex_a : ∃ a ∈ Finset.range d, w ProdSet / (d : ℝ) ≤ w (ProdSet.filter (fun v => v % d = a)) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ a ∈ Finset.range d, w (ProdSet.filter (fun v => v % d = a)) <
        ∑ _a ∈ Finset.range d, (w ProdSet / (d : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hd.ne') hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hpart] at hlt
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hd_ne] at hlt
    linarith
  obtain ⟨a_star, ha_range, ha_w⟩ := hex_a
  let F_a := ProdSet.filter (fun v => v % d = a_star)
  -- Show `F_a` is nonempty and every `v ∈ F_a` is coprime to `d` (hence `Nat.Coprime a_star d`)!
  have hFa_ne : F_a.Nonempty := by
    by_contra hemp
    have ha_w' : w ProdSet / (d : ℝ) ≤ w F_a := ha_w
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at ha_w'
    have hw0 : w ∅ = 0 := by unfold w; simp
    rw [hw0] at ha_w'
    have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (by positivity) hR_ge
    have hpos : 0 < w ProdSet / (d : ℝ) :=
      div_pos (lt_of_lt_of_le (mul_pos (div_pos hR_pos (by norm_num)) hc_hi_pos) hw_ProdSet)
        (Nat.cast_pos.mpr hd)
    linarith
  have hProd_cop : ∀ v ∈ ProdSet, Nat.Coprime v d := by
    intro v hv
    obtain ⟨U, T, hUsub, hTsub, _, rfl⟩ := hProdSet_mem v hv
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.Coprime.prod_left fun p hp => ?_
      have hp' := Finset.mem_filter.mp (hUsub hp)
      have hp_gt : d < p := lt_trans hd_lt_2a0 (Finset.mem_Ioc.mp hp'.1).1
      exact hp'.2.coprime_iff_not_dvd.mpr fun hdvd => by have := Nat.le_of_dvd hd hdvd; omega
    · refine Nat.Coprime.prod_left fun p hp => ?_
      have hp' := Finset.mem_filter.mp (hTsub hp)
      have hp_gt : d < p := lt_of_lt_of_le (by omega) (Finset.mem_Ioc.mp hp'.1).1.le
      exact hp'.2.coprime_iff_not_dvd.mpr fun hdvd => by have := Nat.le_of_dvd hd hdvd; omega
  have ha_cop : Nat.Coprime a_star d := by
    obtain ⟨v0, hv0⟩ := hFa_ne
    have ⟨hv0P, hv0mod⟩ := Finset.mem_filter.mp hv0
    have hcop := hProd_cop v0 hv0P
    rw [← hv0mod]
    exact Nat.coprime_of_dvd fun p hp h1 h2 => by
      have hv_dvd : p ∣ v0 := by
        have hdiv := Nat.div_add_mod v0 d
        rw [← hdiv]
        exact dvd_add (dvd_mul_of_dvd_left h2 _) h1
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hv_dvd h2)
  -- Multiplier `c_star := if d = 1 then 1 else a_star ^ (e - 1)`
  let c_star : ℕ := if d = 1 then 1 else a_star ^ (e - 1)
  have hc_pos : 0 < c_star := by
    dsimp only [c_star]; split_ifs with hd1
    · exact one_pos
    · have ha_pos : 0 < a_star := by
        by_contra h0; push Not at h0
        have ha0 : a_star = 0 := by omega
        rw [ha0, Nat.coprime_zero_left] at ha_cop; omega
      exact pow_pos ha_pos _
  have hc_le : c_star ≤ d ^ e := by
    dsimp only [c_star]; split_ifs with hd1
    · exact one_le_pow₀ hd
    · have ha_le : a_star ≤ d := (Finset.mem_range.mp ha_range).le
      exact le_trans (Nat.pow_le_pow_left ha_le (e - 1)) (Nat.pow_le_pow_right hd (Nat.sub_le e 1))
  have hc_smooth : IsSmooth N c_star := fun p hp hdvd => by
    have h1 := Nat.le_of_dvd hc_pos hdvd
    have h2 : d ^ e ≤ N := by omega
    omega
  have hc_mod : ∀ v ∈ F_a, c_star * v ≡ 1 [MOD d] := by
    intro v hv
    have hv_mod : v % d = a_star := (Finset.mem_filter.mp hv).2
    dsimp only [c_star]; split_ifs with hd1
    · subst hd1; exact Nat.modEq_one
    · have h1 : a_star ^ (e - 1) * v ≡ a_star ^ (e - 1) * a_star [MOD d] :=
        Nat.ModEq.mul_left _ (by rw [Nat.ModEq, hv_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp ha_range)])
      have h2 : a_star ^ (e - 1) * a_star = (a_star ^ Nat.totient d) ^ 2 := by
        rw [← pow_succ, show e - 1 + 1 = 2 * Nat.totient d by dsimp only [e]; omega, mul_comm, pow_mul]
      rw [h2] at h1
      have h3 : (a_star ^ Nat.totient d) ^ 2 ≡ 1 ^ 2 [MOD d] :=
        (Nat.ModEq.pow_totient ha_cop).pow 2
      simpa using h1.trans h3
  -- Form `B_big := F_a.image (c_star * ·)`!
  let B_big := F_a.image (fun v => c_star * v)
  have hw_Bbig : (1 : ℝ) ≤ w B_big := by
    have h1 : w B_big = w F_a / (c_star : ℝ) := by
      unfold w
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hc_pos h), Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => by push_cast; ring
    rw [h1, le_div_iff₀ (by positivity)]
    have hstep1 : (d : ℝ) * (d : ℝ) ^ e ≤ (R : ℝ) / 40 * c_hi := by
      have hmul := (div_le_iff₀ hc_hi_pos).mp hR_ge
      linarith
    have hstep2 : (d : ℝ) ^ e ≤ w ProdSet / (d : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact le_trans (by rw [mul_comm]; exact hstep1) hw_ProdSet
    have hc_r : (c_star : ℝ) ≤ (d : ℝ) ^ e := by exact_mod_cast hc_le
    exact le_trans (by rw [one_mul]; exact hc_r) (le_trans hstep2 ha_w)
  -- Check size, smoothness, factorial divisibility for EVERY `b ∈ B_big`!
  have hBbig_props : ∀ b ∈ B_big,
      (1 ≤ b ∧ b ≡ 1 [MOD d]) ∧
      IsSmooth N b ∧
      N ^ (2 * e) < b ∧
      b ≤ 4 * (2 ^ (N - 1) * N) ^ e ∧
      b ∣ ((N ^ e) ^ 2).factorial := by
    intro b hb
    dsimp only [B_big] at hb
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    have hvP : v ∈ ProdSet := (Finset.mem_filter.mp hv).1
    obtain ⟨U, T, hUsub, hTsub, hTcard, rfl⟩ := hProdSet_mem v hvP
    have hU : ∀ p ∈ U, p.Prime ∧ p ≤ Nat.sqrt N := fun p hp => by
      have hp' := Finset.mem_filter.mp (hUsub hp)
      exact ⟨hp'.2, (Finset.mem_Ioc.mp hp'.1).2⟩
    have hT : ∀ p ∈ T, p.Prime ∧ Nat.sqrt N < p ∧ p ≤ N := fun p hp => by
      have hp' := Finset.mem_filter.mp (hTsub hp)
      exact ⟨hp'.2, (Finset.mem_Ioc.mp hp'.1).1, (Finset.mem_Ioc.mp hp'.1).2⟩
    obtain ⟨hb_smooth, hb_gt, hb_le_z, hb_dvd⟩ :=
      bTail_elem_props he2 hN_4096 hN_4e hc_pos (by omega) hc_smooth hU hT hTcard
    exact ⟨⟨by omega, hc_mod _ hv⟩, hb_smooth, hb_gt, hb_le_z, hb_dvd⟩
  -- Greedy subset `B_tail ⊆ B_big` with `3 / 4 ≤ w B_tail ≤ 4 / 5`!
  have hsmall : ∀ b ∈ B_big, 0 < b ∧ (1 : ℝ) / (b : ℝ) ≤ (4 / 5 : ℝ) - 3 / 4 := by
    intro b hb
    have hgt := (hBbig_props b hb).2.2.1
    have hb20 : 20 ≤ b := by
      have : 20 ≤ N ^ (2 * e) := le_trans (by omega) (Nat.le_self_pow (by omega) N)
      omega
    refine ⟨by omega, ?_⟩
    have : (20 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb20
    have h1 : (1 : ℝ) / (b : ℝ) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  obtain ⟨B_tail, hBtail_sub, hL, hU⟩ :=
    greedy_subset_interval (L := 3 / 4) (U := 4 / 5) (by norm_num) (by norm_num) hsmall
      (le_trans (by norm_num : (4 / 5 : ℝ) ≤ 1) hw_Bbig)
  refine ⟨B_tail,
    fun b hb => (hBbig_props b (hBtail_sub hb)).1,
    fun b hb => (hBbig_props b (hBtail_sub hb)).2.1,
    fun b hb => (hBbig_props b (hBtail_sub hb)).2.2.1,
    fun b hb => (hBbig_props b (hBtail_sub hb)).2.2.2.1,
    fun b hb => (hBbig_props b (hBtail_sub hb)).2.2.2.2,
    hL, hU⟩

/-! ### Unified Circle Method Driver for `A_d = {v ≥ 1 : v ≡ 1 [MOD d]}` -/

/-- Unified Circle Method driver for `A_d = {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d]}`:
given any finite exception set `E0 ⊆ A_d` containing `1`, any `ε_lo > 0`, `α_hi ≥ 1 + ε_lo`,
and any lower cutoff `M_cut`, produces a finite set `D ⊆ A_d` disjoint from `E0` with all elements
`≥ M_cut`, `3 / 4 ≤ w D ≤ 5 / 6`, every `b ∈ E0` dividing `m = D.lcm id`, such that for every
target `r_target` with `1 + ε_lo ≤ w D / (r_target / m) ≤ α_hi`, there exists `D' ⊆ D` with
`w D' = r_target / m`. -/
lemma circle_method_modEq_one (d : ℕ) (hd : 0 < d) (E0 : Finset ℕ)
    (h1_E0 : 1 ∈ E0) (hE0_Ad : ∀ b ∈ E0, 1 ≤ b ∧ b ≡ 1 [MOD d])
    (ε_lo α_hi : ℝ) (hε_lo : 0 < ε_lo) (hα_hi : 1 + ε_lo ≤ α_hi) (M_cut : ℕ) :
    ∃ D : Finset ℕ,
      (∀ n ∈ D, 1 ≤ n ∧ n ≡ 1 [MOD d] ∧ M_cut ≤ n) ∧
      Disjoint D E0 ∧
      (3 / 4 : ℝ) ≤ w D ∧ w D ≤ 5 / 6 ∧
      (∀ b ∈ E0, b ∣ D.lcm id) ∧
      (∀ r_target : ℤ, 0 < r_target →
        1 + ε_lo ≤ w D / ((r_target : ℝ) / ((D.lcm id : ℕ) : ℝ)) →
        w D / ((r_target : ℝ) / ((D.lcm id : ℕ) : ℝ)) ≤ α_hi →
        ∃ D' : Finset ℕ, D' ⊆ D ∧ w D' = (r_target : ℝ) / ((D.lcm id : ℕ) : ℝ)) := by
  let e : ℕ := 2 * Nat.totient d
  have hphi_pos : 0 < Nat.totient d := Nat.totient_pos.mpr hd
  have he2 : 2 ≤ e := by dsimp only [e]; omega
  obtain ⟨X_cm, hX_cm4096, h_cm⟩ := exists_x0_circleMethod e he2 ε_lo α_hi hε_lo hα_hi
  obtain ⟨N_B, hNB_4096, hB_tail_ex⟩ := exists_B_tail_modEq_one d hd
  let E0_max : ℕ := E0.sup id
  let k_exp : ℕ := 10 * e - 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N, hN_cm, hN_B, hN_hyp3, hN_exp, hN_E0, hN_Mcut, hN_d, hN_w⟩ : ∃ N : ℕ,
      X_cm ≤ N ∧ N_B ≤ N ∧
      24 * (400 * e * 16 ^ e) ^ 4 ≤ N ∧
      10 * (k_exp.factorial : ℝ) / (Real.log 2) ^ k_exp < (N : ℝ) ∧
      E0_max + 10 ≤ N ∧ M_cut + 10 ≤ N ∧ d + 10 ≤ N ∧ 120 * (w E0 + 2) ≤ (N : ℝ) := by
    let c_hyp3 : ℕ := 24 * (400 * e * 16 ^ e) ^ 4 + 1
    let c_exp : ℕ := Nat.ceil (10 * (k_exp.factorial : ℝ) / (Real.log 2) ^ k_exp) + 10
    let c_w : ℕ := Nat.ceil (120 * (w E0 + 2)) + 100
    let N0 : ℕ := max (max (max X_cm N_B) (max c_hyp3 c_exp)) (max (max (max E0_max M_cut) d + 10) c_w)
    have h1 : c_hyp3 ≤ N0 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have h2 : c_exp ≤ N0 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have h3 : max (max E0_max M_cut) d + 10 ≤ N0 := le_trans (le_max_left _ _) (le_max_right _ _)
    have h4 : c_w ≤ N0 := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨N0,
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      by dsimp only [c_hyp3] at h1; omega,
      ?_, by omega, by omega, by omega, ?_⟩
    · have h2' : Nat.ceil (10 * (k_exp.factorial : ℝ) / (Real.log 2) ^ k_exp) < N0 := by
        dsimp only [c_exp] at h2; omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr h2')
    · have h4' : Nat.ceil (120 * (w E0 + 2)) ≤ N0 := le_trans (Nat.le_add_right _ 100) h4
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h4')
  have hN_4096 : 4096 ≤ N := le_trans hX_cm4096 hN_cm
  obtain ⟨B_tail, hBt_Ad, hBt_sm, hBt_gt, hBt_z, hBt_dvd, hBt_lo, hBt_hi⟩ := hB_tail_ex N hN_B
  -- Build `x_fn`, `Q_fn`, `B_set`, `D_set`!
  let x_fn : Fin N → ℕ := fun i => 2 ^ i.1 * N
  let Q_fn : Fin N → Finset ℕ := fun i =>
    ((Finset.Ioc (x_fn i) (2 * x_fn i)).filter Nat.Prime).image (fun p => p ^ e)
  let QAll_set : Finset ℕ := Finset.univ.biUnion Q_fn
  let B_set : Finset ℕ := E0 ∪ B_tail
  let Z_set : Finset ℕ := (B_set ×ˢ QAll_set.powerset).image (fun p => p.1 * ∏ q ∈ p.2, q)
  let D_set : Finset ℕ := Z_set \ E0
  have hinj_pow : ∀ a b : ℕ, a ^ e = b ^ e → a = b := fun a b h =>
    (Nat.pow_left_inj (by omega : e ≠ 0)).mp h
  have hQ_mem : ∀ i : Fin N, ∀ q ∈ Q_fn i, (x_fn i) ^ e ≤ q ∧ q < (2 * x_fn i) ^ e := by
    intro i q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_lt : p < 2 * x_fn i := by
      rcases lt_or_eq_of_le hp.1.2 with hlt | heq
      · exact hlt
      · exfalso
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp (heq ▸ dvd_mul_right 2 _) |>.symm
        have hxge : 4096 ≤ x_fn i := le_trans hN_4096 (Nat.le_mul_of_pos_left N (pow_pos two_pos i.1))
        omega
    exact ⟨Nat.pow_le_pow_left hp.1.1.le e, Nat.pow_lt_pow_left hp_lt (by omega)⟩
  have hQ_card_eq : ∀ i : Fin N, (Q_fn i).card = ((Finset.Ioc (x_fn i) (2 * x_fn i)).filter Nat.Prime).card :=
    fun i => Finset.card_image_of_injOn fun a _ b _ h => hinj_pow a b h
  have hQ_card_lb : ∀ i : Fin N, (x_fn i : ℝ) / (10 * Real.log (x_fn i : ℝ)) ≤ ((Q_fn i).card : ℝ) := by
    intro i; rw [hQ_card_eq i]
    exact pi_dyadic_lower_bound (le_trans hN_4096 (Nat.le_mul_of_pos_left N (pow_pos two_pos i.1)))
  have hQ_card_ub : ∀ i : Fin N, (Q_fn i).card ≤ x_fn i := by
    intro i; rw [hQ_card_eq i]
    calc ((Finset.Ioc (x_fn i) (2 * x_fn i)).filter Nat.Prime).card
        ≤ (Finset.Ioc (x_fn i) (2 * x_fn i)).card := Finset.card_filter_le _ _
      _ = x_fn i := by rw [Nat.card_Ioc]; omega
  have hQ_prime : ∀ q ∈ QAll_set, ∃ p : ℕ, p.Prime ∧ N < p ∧ p < N * 2 ^ N ∧ q = p ^ e := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    rcases hq with ⟨i, _, hqi⟩
    rcases Finset.mem_image.mp hqi with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_lt : p < 2 * x_fn i := by
      rcases lt_or_eq_of_le hp.1.2 with hlt | heq
      · exact hlt
      · exfalso
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp (heq ▸ dvd_mul_right 2 _) |>.symm
        have hxge : 4096 ≤ x_fn i := le_trans hN_4096 (Nat.le_mul_of_pos_left N (pow_pos two_pos i.1))
        omega
    have hN_le : N ≤ x_fn i := Nat.le_mul_of_pos_left N (pow_pos two_pos i.1)
    have hhi : 2 * x_fn i ≤ N * 2 ^ N := by
      dsimp only [x_fn]
      have : 2 * (2 ^ i.1 * N) = N * 2 ^ (i.1 + 1) := by ring
      rw [this]
      exact Nat.mul_le_mul_left N (Nat.pow_le_pow_right two_pos i.2)
    exact ⟨p, hp.2, by omega, by omega, rfl⟩
  have hprime_mem_QAll : ∀ p : ℕ, p.Prime → N < p → p < N * 2 ^ N → p ^ e ∈ QAll_set := by
    intro p hp hp_lo hp_hi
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
        dsimp only [x_fn]; rw [show 2 * (2 ^ k * N) = 2 ^ (k + 1) * N by ring]; exact hk_le⟩, hp⟩, rfl⟩⟩
  have hQ_coprime : ∀ i j, ∀ q1 ∈ Q_fn i, ∀ q2 ∈ Q_fn j, q1 ≠ q2 → Nat.Coprime q1 q2 := by
    intro i j q1 hq1 q2 hq2 hne
    obtain ⟨p1, hp1, _, _, rfl⟩ := hQ_prime q1 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq1⟩)
    obtain ⟨p2, hp2, _, _, rfl⟩ := hQ_prime q2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hq2⟩)
    have hpne : p1 ≠ p2 := fun h => hne (by rw [h])
    exact ((Nat.coprime_primes hp1 hp2).mpr hpne).pow e e
  have hQ_mod1 : ∀ q ∈ QAll_set, q ≡ 1 [MOD d] := by
    intro q hq
    obtain ⟨p, hp, hpN, _, rfl⟩ := hQ_prime q hq
    have hcop : Nat.Coprime p d :=
      hp.coprime_iff_not_dvd.mpr fun hdvd => by have := Nat.le_of_dvd hd hdvd; omega
    have h1 : p ^ e = (p ^ Nat.totient d) ^ 2 := by dsimp only [e]; rw [mul_comm, pow_mul]
    rw [h1]
    simpa using (Nat.ModEq.pow_totient hcop).pow 2
  have hB_Ad : ∀ b ∈ B_set, 1 ≤ b ∧ b ≡ 1 [MOD d] := by
    intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · exact hE0_Ad b h
    · exact hBt_Ad b h
  have hB_smooth : ∀ b ∈ B_set, IsSmooth N b := by
    intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · intro p hp hdvd
      have hle : b ≤ E0_max := Finset.le_sup (f := id) h
      have hpos : 0 < b := (hE0_Ad b h).1
      have := Nat.le_of_dvd hpos hdvd
      omega
    · exact hBt_sm b h
  have hB_coprime : ∀ b ∈ B_set, ∀ i, ∀ q ∈ Q_fn i, Nat.Coprime b q := by
    intro b hb i q hq
    obtain ⟨p, hp, hpN, _, rfl⟩ := hQ_prime q (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩)
    refine Nat.Coprime.pow_right e ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd; have := hB_smooth b hb p hp hdvd; omega
  have hB_le_z : ∀ b ∈ B_set, b ≤ 4 * (x_fn ⟨N - 1, by omega⟩) ^ e := by
    intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · have hle : b ≤ E0_max := Finset.le_sup (f := id) h
      have hN_le : N ≤ (2 ^ (N - 1) * N) ^ e :=
        le_trans (Nat.le_mul_of_pos_left N (pow_pos two_pos _)) (Nat.le_self_pow (by omega) _)
      dsimp only [x_fn]; omega
    · exact hBt_z b h
  have hB_dvd_fact : ∀ b ∈ B_set, b ∣ ((N ^ e) ^ 2).factorial := by
    intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · have hle : b ≤ E0_max := Finset.le_sup (f := id) h
      have hb_le : b ≤ (N ^ e) ^ 2 := by
        have : N ≤ (N ^ e) ^ 2 := le_trans (Nat.le_self_pow (by omega) N) (Nat.le_self_pow (by omega) _)
        omega
      exact Nat.dvd_factorial (hE0_Ad b h).1 hb_le
    · exact hBt_dvd b h
  -- Check `D_set` membership properties!
  have hD_Ad : ∀ n ∈ D_set, 1 ≤ n ∧ n ≡ 1 [MOD d] ∧ M_cut ≤ n := by
    intro n hn
    have ⟨hnZ, hnE0⟩ := Finset.mem_sdiff.mp hn
    rcases Finset.mem_image.mp hnZ with ⟨⟨b, S⟩, hmem, rfl⟩
    have ⟨hb, hS⟩ := Finset.mem_product.mp hmem
    dsimp only at hnE0 ⊢
    have hSsub := Finset.mem_powerset.mp hS
    have hS_pos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => by
      obtain ⟨p, hp, _, _, rfl⟩ := hQ_prime q (hSsub hq); exact pow_pos hp.pos e
    have hS_mod1 : (∏ q ∈ S, q) ≡ 1 [MOD d] := by
      have hall : ∀ T : Finset ℕ, T ⊆ QAll_set → (∏ q ∈ T, q) ≡ 1 [MOD d] := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro _; simp [Nat.ModEq]
        | cons q U hqU ih =>
          intro hTsub
          rw [Finset.prod_cons]
          simpa using (hQ_mod1 q (hTsub (Finset.mem_cons_self q U))).mul
            (ih (fun x hx => hTsub (Finset.mem_cons_of_mem hx)))
      exact hall S hSsub
    have h1 : 1 ≤ b * ∏ q ∈ S, q := Nat.mul_pos (hB_Ad b hb).1 hS_pos
    have hmod : b * ∏ q ∈ S, q ≡ 1 [MOD d] := by
      simpa using (hB_Ad b hb).2.mul hS_mod1
    have hge_N : N ≤ b * ∏ q ∈ S, q := by
      by_cases hSne : S.Nonempty
      · obtain ⟨q0, hq0⟩ := hSne
        obtain ⟨p0, _, hp0N, _, rfl⟩ := hQ_prime q0 (hSsub hq0)
        have hq0_le : p0 ^ e ≤ ∏ q ∈ S, q := by
          rw [← Finset.mul_prod_erase _ _ hq0]
          exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun q hq => by
            obtain ⟨p, hp, _, _, rfl⟩ := hQ_prime q (hSsub (Finset.mem_erase.mp hq).2)
            exact pow_pos hp.pos e)
        have hN_le : N ≤ p0 ^ e := le_trans hp0N.le (Nat.le_self_pow (by omega) p0)
        exact le_trans hN_le (le_trans hq0_le (Nat.le_mul_of_pos_left _ (hB_Ad b hb).1))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.prod_empty, mul_one] at hnE0 ⊢
        rcases Finset.mem_union.mp hb with h | h
        · exact absurd h hnE0
        · have hgt := hBt_gt b h
          have hNe : N ≤ N ^ (2 * e) := Nat.le_self_pow (by omega) N
          dsimp only [e] at hNe
          omega
    exact ⟨h1, hmod, by omega⟩
  -- Disjointness `Disjoint D_set E0` and `Disjoint E0 B_tail`
  have hdisj_DE0 : Disjoint D_set E0 := Finset.sdiff_disjoint
  have hdisj_E0Bt : Disjoint E0 B_tail := by
    rw [Finset.disjoint_left]; intro b hbE hbBt
    have h1 : b ≤ E0_max := Finset.le_sup (f := id) hbE
    have h2 : N ^ (2 * e) < b := hBt_gt b hbBt
    have h3 : N ≤ N ^ (2 * e) := Nat.le_self_pow (by omega) N
    omega
  -- Weight bounds `3 / 4 ≤ w D_set ≤ 5 / 6`!
  have hwD_bounds : (3 / 4 : ℝ) ≤ w D_set ∧ w D_set ≤ 5 / 6 := by
    -- Lower bound: `B_tail ⊆ D_set`!
    have hBt_sub_D : B_tail ⊆ D_set := by
      intro b hb
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_image.mpr ⟨(b, ∅), Finset.mem_product.mpr ⟨Finset.mem_union_right _ hb, Finset.empty_mem_powerset _⟩, by simp⟩,
        fun hbE => Finset.disjoint_left.mp hdisj_E0Bt hbE hb⟩
    have hlo : (3 / 4 : ℝ) ≤ w D_set := le_trans hBt_lo (w_mono hBt_sub_D)
    -- Upper bound: `w D_set + w E0 = w B_set * ∏_{q ∈ QAll_set} (1 + 1 / q)`!
    have hhi : w D_set ≤ 5 / 6 := by
      have hsub_union : D_set ∪ E0 ⊆ Z_set := Finset.union_subset Finset.sdiff_subset fun b hb =>
        Finset.mem_image.mpr ⟨(b, ∅), Finset.mem_product.mpr ⟨Finset.mem_union_left _ hb, Finset.empty_mem_powerset _⟩, by simp⟩
      have hwZ_le : w Z_set ≤ w B_set * ∏ q ∈ QAll_set, (1 + (1 : ℝ) / (q : ℝ)) := by
        unfold w
        calc ∑ d ∈ Z_set, (1 : ℝ) / (d : ℝ)
            ≤ ∑ p ∈ B_set ×ˢ QAll_set.powerset, (1 : ℝ) / ((p.1 * ∏ q ∈ p.2, q : ℕ) : ℝ) :=
              Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
          _ = (∑ b ∈ B_set, (1 : ℝ) / (b : ℝ)) * ∏ q ∈ QAll_set, (1 + (1 : ℝ) / (q : ℝ)) := by
              rw [Finset.sum_product, Finset.prod_one_add, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Nat.cast_mul, ← one_div_mul_one_div, Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
      have hwDE : w D_set + w E0 ≤ w Z_set := by
        rw [← w_union_disjoint hdisj_DE0]; exact w_mono hsub_union
      have hwB_eq : w B_set = w E0 + w B_tail := w_union_disjoint hdisj_E0Bt
      -- Bound `∑ q ∈ QAll_set, 1 / q ≤ 2 / N`!
      have hQ_sum : ∑ q ∈ QAll_set, (1 : ℝ) / (q : ℝ) ≤ 2 / (N : ℝ) := by
        have hbi : ∑ q ∈ QAll_set, (1 : ℝ) / (q : ℝ) ≤ ∑ i : Fin N, ∑ q ∈ Q_fn i, (1 : ℝ) / (q : ℝ) :=
          sum_biUnion_le_of_nonneg fun _ _ => by positivity
        have hterm_i : ∀ i : Fin N, ∑ q ∈ Q_fn i, (1 : ℝ) / (q : ℝ) ≤ (1 / (N : ℝ)) * (1 / 2 : ℝ) ^ i.1 := by
          intro i
          have hxi_pos : (0 : ℝ) < (x_fn i : ℝ) := by dsimp only [x_fn]; positivity
          have h1 : ∑ q ∈ Q_fn i, (1 : ℝ) / (q : ℝ) ≤ ((Q_fn i).card : ℝ) * (1 / (x_fn i : ℝ) ^ e) := by
            calc ∑ q ∈ Q_fn i, (1 : ℝ) / (q : ℝ)
                ≤ ∑ _q ∈ Q_fn i, (1 : ℝ) / (x_fn i : ℝ) ^ e :=
                  Finset.sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hQ_mem i q hq).1)
              _ = ((Q_fn i).card : ℝ) * (1 / (x_fn i : ℝ) ^ e) := by rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Q_fn i).card : ℝ) ≤ (x_fn i : ℝ) := by exact_mod_cast hQ_card_ub i
          have h2 : ((Q_fn i).card : ℝ) * (1 / (x_fn i : ℝ) ^ e) ≤ 1 / (x_fn i : ℝ) := by
            have hpow : (x_fn i : ℝ) ^ 2 ≤ (x_fn i : ℝ) ^ e :=
              pow_le_pow_right₀ (by dsimp only [x_fn]; norm_cast; have := Nat.le_mul_of_pos_left N (pow_pos two_pos i.1); omega) he2
            calc ((Q_fn i).card : ℝ) * (1 / (x_fn i : ℝ) ^ e)
                ≤ (x_fn i : ℝ) * (1 / (x_fn i : ℝ) ^ 2) :=
                  mul_le_mul hcard (one_div_le_one_div_of_le (by positivity) hpow) (by positivity) hxi_pos.le
              _ = 1 / (x_fn i : ℝ) := by field_simp [hxi_pos.ne']
          have h3 : 1 / (x_fn i : ℝ) = (1 / (N : ℝ)) * (1 / 2 : ℝ) ^ i.1 := by
            dsimp only [x_fn]; push_cast; rw [one_div_pow]; ring
          linarith
        calc ∑ q ∈ QAll_set, (1 : ℝ) / (q : ℝ)
            ≤ ∑ i : Fin N, ∑ q ∈ Q_fn i, (1 : ℝ) / (q : ℝ) := hbi
          _ ≤ ∑ i : Fin N, (1 / (N : ℝ)) * (1 / 2 : ℝ) ^ i.1 := Finset.sum_le_sum fun i _ => hterm_i i
          _ = (1 / (N : ℝ)) * ∑ i : Fin N, (1 / 2 : ℝ) ^ i.1 := by rw [← Finset.mul_sum]
          _ ≤ (1 / (N : ℝ)) * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ k) N]
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
              have hrew : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
              linarith
          _ = 2 / (N : ℝ) := by ring
      have hprod_sub : (∏ q ∈ QAll_set, (1 + (1 : ℝ) / (q : ℝ))) - 1 ≤ 4 / (N : ℝ) := by
        have h1 := prod_one_add_le_exp_sum QAll_set (fun q => (1 : ℝ) / (q : ℝ)) (fun _ _ => by positivity)
        have h2 : Real.exp (∑ q ∈ QAll_set, (1 : ℝ) / (q : ℝ)) ≤ Real.exp (2 / (N : ℝ)) :=
          Real.exp_le_exp.mpr hQ_sum
        have h2N : 2 / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; have : (4 : ℝ) ≤ (N : ℝ) := by norm_cast; omega
          linarith
        have h3 := exp_sub_one_le_two_mul (by positivity : 0 ≤ 2 / (N : ℝ)) h2N
        have h4 : 2 * (2 / (N : ℝ)) = 4 / (N : ℝ) := by ring
        linarith
      have hwB_le : w B_set ≤ w E0 + 2 := by linarith
      have hwB_nn : 0 ≤ w B_set := w_nonneg B_set
      have hprod_ge1 : (1 : ℝ) ≤ ∏ q ∈ QAll_set, (1 + (1 : ℝ) / (q : ℝ)) :=
        one_le_prod_real QAll_set _ fun q _ => by
          have hnn : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ) := by positivity
          linarith
      have hmul : w B_set * ((∏ q ∈ QAll_set, (1 + (1 : ℝ) / (q : ℝ))) - 1) ≤ (w E0 + 2) * (4 / (N : ℝ)) :=
        mul_le_mul hwB_le hprod_sub (by linarith) (by linarith [w_nonneg E0])
      have hNw : 120 * (w E0 + 2) ≤ (N : ℝ) := hN_w
      have htiny : (w E0 + 2) * (4 / (N : ℝ)) ≤ 1 / 30 := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ hN_pos (by norm_num)]
        linarith
      linarith
    exact ⟨hlo, hhi⟩
  -- Every `b ∈ E0` divides `m := D_set.lcm id`!
  let m : ℕ := D_set.lcm id
  have hD_pos : ∀ n ∈ D_set, 0 < n := fun n hn => (hD_Ad n hn).1
  have hm_pos : 0 < m := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨n, hn, hn0⟩; exact (hD_pos n hn).ne' hn0
  have hQ0_ne : (Q_fn ⟨0, by omega⟩).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := hQ_card_lb ⟨0, by omega⟩
    have hlog : 0 < Real.log (x_fn ⟨0, by omega⟩ : ℝ) := Real.log_pos (by dsimp only [x_fn]; norm_cast; omega)
    have hpos : 0 < (x_fn ⟨0, by omega⟩ : ℝ) / (10 * Real.log (x_fn ⟨0, by omega⟩ : ℝ)) := by
      dsimp only [x_fn]; positivity
    exact_mod_cast lt_of_lt_of_le hpos h1
  have hE0_dvd_m : ∀ b ∈ E0, b ∣ m := by
    intro b hb
    obtain ⟨q0, hq0⟩ := hQ0_ne
    have hq0_all : q0 ∈ QAll_set := Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hq0⟩
    have hbq_memZ : b * q0 ∈ Z_set :=
      Finset.mem_image.mpr ⟨(b, {q0}), Finset.mem_product.mpr ⟨Finset.mem_union_left _ hb,
        Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hq0_all)⟩, by simp⟩
    have hbq_notE0 : b * q0 ∉ E0 := by
      intro hE
      have hcop := hB_coprime (b * q0) (Finset.mem_union_left _ hE) ⟨0, by omega⟩ q0 hq0
      have hdvd1 : q0 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_left q0 b) dvd_rfl
      have hq0_ge := (hQ_mem ⟨0, by omega⟩ q0 hq0).1
      have : 4 ≤ q0 := by
        dsimp only [x_fn] at hq0_ge
        have h0eq : (2 ^ 0 * N) ^ e = N ^ e := by simp
        rw [h0eq] at hq0_ge
        have h1 : 4 ≤ N ^ e := le_trans (by omega) (Nat.le_self_pow (by omega) N)
        omega
      have := Nat.dvd_one.mp hdvd1; omega
    exact dvd_trans (dvd_mul_right b q0) (Finset.dvd_lcm (Finset.mem_sdiff.mpr ⟨hbq_memZ, hbq_notE0⟩))
  -- Return `D_set` and prove the circle-method solver closure for any valid `r_target`!
  refine ⟨D_set, hD_Ad, hdisj_DE0, hwD_bounds.1, hwD_bounds.2, hE0_dvd_m, ?_⟩
  intro r_target hr_pos hα_lo hα_hi'
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hr_div_pos : 0 < (r_target : ℝ) / (m : ℝ) := div_pos (by exact_mod_cast hr_pos) hm_pos_r
  let α : ℝ := w D_set / ((r_target : ℝ) / (m : ℝ))
  have hα_gt1 : 1 < α := by dsimp only [α, m]; linarith
  let C : CircleMethodData := {
    e := e
    he := he2
    s := N
    hs := by omega
    x := x_fn
    hx_step := fun i hi => by dsimp only [x_fn]; rw [_root_.pow_succ']; ring_nf; exact le_rfl
    Q := Q_fn
    hQ_mem := hQ_mem
    hQ_card_lb := hQ_card_lb
    hQ_card_ub := hQ_card_ub
    hQ_coprime := hQ_coprime
    B := B_set
    E := E0
    D := D_set
    h1_mem_B := Finset.mem_union_left _ h1_E0
    hB_pos := fun b hb => (hB_Ad b hb).1
    hB_coprime := hB_coprime
    hE_sub_B := Finset.subset_union_left
    hE_small := fun b hb hlt => by
      rcases Finset.mem_union.mp hb with h | h
      · exact h
      · exfalso
        have hgt := hBt_gt b h
        dsimp only [x_fn] at hlt; simp at hlt
        rw [← pow_mul, mul_comm e 2] at hlt
        dsimp only [e] at hlt
        omega
    hB_le_z := hB_le_z
    hD_eq := fun n => by
      simp only [D_set, Z_set, Finset.mem_sdiff, Finset.mem_image, Finset.mem_product,
        Finset.mem_powerset, Prod.exists]
      constructor
      · rintro ⟨⟨b, S, ⟨hb, hS⟩, rfl⟩, hnE⟩; exact ⟨hnE, b, hb, S, hS, rfl⟩
      · rintro ⟨hnE, b, hb, S, hS, rfl⟩; exact ⟨⟨b, S, ⟨hb, hS⟩, rfl⟩, hnE⟩
    m := m
    hm_pos := hm_pos
    hm_eq_lcm := fun n => ⟨fun h => Finset.lcm_dvd h, fun h x hx => dvd_trans (Finset.dvd_lcm hx) h⟩
    r_target := r_target
    α := α
    hα := hα_gt1
    hw_eq := by dsimp only [α]; field_simp [hr_div_pos.ne']
  }
  -- Verify Hypothesis 3 for `C` at exponent `e ≥ 2`!
  have h_hyp3 : ∀ h : ℤ, (C.y0 : ℤ) ≤ 2 * |h| → |h| ≤ (C.y0 : ℤ) ^ (C.t - 2) →
      (C.r2 : ℝ) ≤ ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
    intro h hlo hhi
    have hCx0 : C.x0 = N := by simp [C, CircleMethodData.x0, CircleMethodData.i0, x_fn]
    have hCy0 : C.y0 = N ^ e := by simp [C, CircleMethodData.y0, CircleMethodData.y, CircleMethodData.i0, x_fn]
    have hCt : C.t = 10 * e := rfl
    have habs_eq : |h| = (h.natAbs : ℤ) := (Int.natCast_natAbs h).symm
    rw [hCy0, habs_eq] at hlo hhi
    rw [hCt] at hhi
    -- Integer `e`-th root `u := Nat.find (fun k => 2 * h.natAbs < (k + 1) ^ e)`
    have hex_u : ∃ k : ℕ, 2 * h.natAbs < (k + 1) ^ e :=
      ⟨2 * h.natAbs, lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by omega) _)⟩
    classical
    let u := Nat.find hex_u
    have hu_hi : 2 * h.natAbs < (u + 1) ^ e := Nat.find_spec hex_u
    have hu_ge_N : N ≤ u := by
      by_contra hlt; push Not at hlt
      have h1 : (u + 1) ^ e ≤ N ^ e := Nat.pow_le_pow_left hlt e
      have h2 : N ^ e ≤ 2 * h.natAbs := by exact_mod_cast hlo
      omega
    have hu_lo : u ^ e ≤ 2 * h.natAbs := by
      have hnot := Nat.find_min hex_u (by omega : u - 1 < u)
      push Not at hnot
      rwa [show u - 1 + 1 = u by omega] at hnot
    have hu_le : u ≤ 2 * N ^ (10 * e - 2) := by
      by_contra hgt; push Not at hgt
      have h1 : (2 * N ^ (10 * e - 2)) ^ e < u ^ e := Nat.pow_lt_pow_left hgt (by omega)
      have h2 : h.natAbs ≤ (N ^ e) ^ (10 * e - 2) := by exact_mod_cast hhi
      have h3 : (2 * N ^ (10 * e - 2)) ^ e = 2 ^ e * (N ^ e) ^ (10 * e - 2) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (10 * e - 2) e]
      have h4 : 4 ≤ 2 ^ e := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right two_pos he2)
      have h5 : 4 * h.natAbs ≤ (2 * N ^ (10 * e - 2)) ^ e := by
        rw [h3]; exact Nat.mul_le_mul h4 h2
      omega
    have h2u_lt : 2 * (u + 1) < N * 2 ^ N := by
      -- `10 * N ^ (10 * e - 3) < 2 ^ N` via `pow_div_factorial_le_exp`!
      have h10 : 10 * (N : ℝ) ^ (10 * e - 3) < (2 : ℝ) ^ N := by
        have h2eq : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [h2eq]
        have hexp := pow_div_factorial_le_exp (by positivity : 0 ≤ (N : ℝ) * Real.log 2) k_exp
        have hN_ceil : 10 * (k_exp.factorial : ℝ) / (Real.log 2) ^ k_exp < (N : ℝ) := hN_exp
        have hstep : 10 * (N : ℝ) ^ (10 * e - 3) < ((N : ℝ) * Real.log 2) ^ k_exp / (k_exp.factorial : ℝ) := by
          rw [lt_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k_exp)), mul_pow]
          have hk_eq : k_exp = (10 * e - 3) + 1 := by dsimp only [k_exp]; omega
          rw [hk_eq, pow_succ (N : ℝ) (10 * e - 3)]
          have hmul := (div_lt_iff₀ (by positivity : 0 < (Real.log 2) ^ k_exp)).mp hN_ceil
          rw [hk_eq] at hmul
          have hmul2 := mul_lt_mul_of_pos_right hmul (by positivity : 0 < (N : ℝ) ^ (10 * e - 3))
          linarith
        exact lt_of_lt_of_le hstep hexp
      have h10_nat : 10 * N ^ (10 * e - 3) < 2 ^ N := by exact_mod_cast h10
      have h1 : 2 * (u + 1) ≤ 10 * N ^ (10 * e - 2) := by
        have hN_pow : 1 ≤ N ^ (10 * e - 2) := one_le_pow₀ (by omega)
        linarith
      have h2 : 10 * N ^ (10 * e - 2) < N * 2 ^ N := by
        have hexp_eq : 10 * e - 2 = (10 * e - 3) + 1 := by omega
        calc 10 * N ^ (10 * e - 2) = N * (10 * N ^ (10 * e - 3)) := by rw [hexp_eq, pow_succ]; ring
          _ < N * 2 ^ N := Nat.mul_lt_mul_of_pos_left h10_nat (by omega)
      omega
    let P_h := (Finset.Ioc (u + 1) (2 * (u + 1))).filter Nat.Prime
    have hPh_sub : P_h.image (fun p => p ^ e) ⊆ C.D := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
      have ⟨hpIoc, hp_pr⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_Ioc] at hpIoc
      have hpe_Q : p ^ e ∈ QAll_set := hprime_mem_QAll p hp_pr (by omega) (by omega)
      simpa [C] using C.mul_prod_mem_D (by rw [hCx0]; omega) (Finset.mem_union_left _ h1_E0)
        (S := {p ^ e}) (Finset.singleton_subset_iff.mpr hpe_Q) (Finset.singleton_nonempty _)
    have hsum1 : ∑ p ∈ P_h, ((centRem h (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ)) ^ 2 ≤
        ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := by
      rw [← Finset.sum_image (f := fun d => ((centRem h d : ℝ) / (d : ℝ)) ^ 2) (fun a _ b _ h => hinj_pow a b h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hPh_sub (fun _ _ _ => by positivity)
    have hterm : ∀ p ∈ P_h, (1 / (4 * (16 : ℝ) ^ e)) ≤ ((centRem h (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ)) ^ 2 := by
      intro p hp
      have ⟨hpIoc, hp_pr⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_Ioc] at hpIoc
      have h2h_lt : 2 * |h| < ((p ^ e : ℕ) : ℤ) := by
        have h2 : (u + 1) ^ e < p ^ e := Nat.pow_lt_pow_left hpIoc.1 (by omega)
        have h3 : 2 * h.natAbs < p ^ e := lt_trans hu_hi h2
        have h4 : |h| = (h.natAbs : ℤ) := (Int.natCast_natAbs h).symm
        rw [h4]; exact_mod_cast h3
      rw [centRem_eq_self_of_abs_le (pow_pos hp_pr.pos e) h2h_lt]
      have hpe_le : p ^ e ≤ 2 * 4 ^ e * h.natAbs := by
        have hp_le : p ≤ 4 * u := by omega
        calc p ^ e ≤ (4 * u) ^ e := Nat.pow_le_pow_left hp_le e
          _ = 4 ^ e * u ^ e := mul_pow 4 u e
          _ ≤ 4 ^ e * (2 * h.natAbs) := Nat.mul_le_mul_left _ hu_lo
          _ = 2 * 4 ^ e * h.natAbs := by ring
      have hfrac : (1 : ℝ) / (2 * (4 : ℝ) ^ e) ≤ |(h : ℝ)| / ((p ^ e : ℕ) : ℝ) := by
        have hpe_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp_pr.pos e)
        rw [div_le_div_iff₀ (by positivity) hpe_pos]
        have hcast : ((p ^ e : ℕ) : ℝ) ≤ 2 * (4 : ℝ) ^ e * |(h : ℝ)| := by
          have habs_r : |(h : ℝ)| = (h.natAbs : ℝ) := by
            rw [← Int.cast_abs, habs_eq, Int.cast_natCast]
          rw [habs_r]; exact_mod_cast hpe_le
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hfrac 2
      conv_rhs at hsq => rw [div_pow, sq_abs, ← div_pow]
      have heq16 : ((1 : ℝ) / (2 * (4 : ℝ) ^ e)) ^ 2 = 1 / (4 * (16 : ℝ) ^ e) := by
        rw [one_div_pow, mul_pow, ← pow_mul, mul_comm e 2, pow_mul]; norm_num
      rwa [heq16] at hsq
    have hPh_card := pi_dyadic_lower_bound (n := u + 1) (by omega)
    have hlog_u : Real.log ((u + 1 : ℕ) : ℝ) ≤ (10 * (e : ℝ)) * Real.log (N : ℝ) := by
      have hu1_le : u + 1 ≤ N ^ (10 * e) := by
        have h1 : 3 * N ^ (10 * e - 2) ≤ N ^ (10 * e) := by
          have hexp : 10 * e = (10 * e - 2) + 2 := by omega
          calc 3 * N ^ (10 * e - 2)
              ≤ N ^ 2 * N ^ (10 * e - 2) :=
                Nat.mul_le_mul_right _ (le_trans (by omega : 3 ≤ N) (Nat.le_self_pow (by decide : 2 ≠ 0) N))
            _ = N ^ (10 * e - 2) * N ^ 2 := mul_comm _ _
            _ = N ^ (10 * e) := by rw [← pow_add, ← hexp]
        have hN_pow : 1 ≤ N ^ (10 * e - 2) := one_le_pow₀ (by omega)
        linarith
      have h1 : ((u + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (10 * e) := by exact_mod_cast hu1_le
      calc Real.log ((u + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ (10 * e)) := Real.log_le_log (by positivity) h1
        _ = (10 * (e : ℝ)) * Real.log (N : ℝ) := by rw [Real.log_pow]; push_cast; ring
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by norm_cast; omega)
    have hlogu_pos : 0 < Real.log ((u + 1 : ℕ) : ℝ) := Real.log_pos (by norm_cast; omega)
    have hr2_le : (C.r2 : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / (10 * Real.log ((u + 1 : ℕ) : ℝ)) * (1 / (4 * (16 : ℝ) ^ e)) := by
      have hCr2 : C.r2 = Nat.sqrt N := by unfold CircleMethodData.r2; rw [hCx0]
      rw [hCr2]
      have hstep1 : (N : ℝ) / (400 * (e : ℝ) * (16 : ℝ) ^ e * Real.log (N : ℝ)) ≤
          ((u + 1 : ℕ) : ℝ) / (10 * Real.log ((u + 1 : ℕ) : ℝ)) * (1 / (4 * (16 : ℝ) ^ e)) := by
        have hrew : ((u + 1 : ℕ) : ℝ) / (10 * Real.log ((u + 1 : ℕ) : ℝ)) * (1 / (4 * (16 : ℝ) ^ e)) =
            ((u + 1 : ℕ) : ℝ) / (40 * (16 : ℝ) ^ e * Real.log ((u + 1 : ℕ) : ℝ)) := by ring
        rw [hrew]
        refine div_le_div₀ (by positivity) (by exact_mod_cast (by omega : N ≤ u + 1)) (by positivity) ?_
        have := mul_le_mul_of_nonneg_left hlog_u (by positivity : 0 ≤ 40 * (16 : ℝ) ^ e)
        linarith
      have hstep2 : (Nat.sqrt N : ℝ) ≤ (N : ℝ) / (400 * (e : ℝ) * (16 : ℝ) ^ e * Real.log (N : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        apply le_of_pow_le_pow_real (k := 4) (by omega) (Nat.cast_nonneg _)
        have hlog4 := log_pow_le_factorial_mul (x := (N : ℝ)) (by norm_cast; omega) 4
        have hsq2 : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
          have : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
          rw [sq]; exact_mod_cast this
        have hsq4 : (Nat.sqrt N : ℝ) ^ 4 ≤ (N : ℝ) ^ 2 := by
          calc (Nat.sqrt N : ℝ) ^ 4 = ((Nat.sqrt N : ℝ) ^ 2) ^ 2 := by ring
            _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hsq2 2
        have hN_big : 24 * (400 * (e : ℝ) * (16 : ℝ) ^ e) ^ 4 ≤ (N : ℝ) := by
          exact_mod_cast hN_hyp3
        calc ((Nat.sqrt N : ℝ) * (400 * (e : ℝ) * (16 : ℝ) ^ e * Real.log (N : ℝ))) ^ 4
            = (400 * (e : ℝ) * (16 : ℝ) ^ e) ^ 4 * (Nat.sqrt N : ℝ) ^ 4 * (Real.log (N : ℝ)) ^ 4 := by ring
          _ ≤ (400 * (e : ℝ) * (16 : ℝ) ^ e) ^ 4 * (N : ℝ) ^ 2 * (((Nat.factorial 4 : ℕ) : ℝ) * (N : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq4 (by positivity)) hlog4 (by positivity) (by positivity)
          _ = (24 * (400 * (e : ℝ) * (16 : ℝ) ^ e) ^ 4) * (N : ℝ) ^ 3 := by norm_num; ring
          _ ≤ (N : ℝ) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hN_big (by positivity)
          _ = (N : ℝ) ^ 4 := by ring
      exact le_trans hstep2 hstep1
    calc (C.r2 : ℝ)
        ≤ ((u + 1 : ℕ) : ℝ) / (10 * Real.log ((u + 1 : ℕ) : ℝ)) * (1 / (4 * (16 : ℝ) ^ e)) := hr2_le
      _ ≤ (P_h.card : ℝ) * (1 / (4 * (16 : ℝ) ^ e)) := mul_le_mul_of_nonneg_right hPh_card (by positivity)
      _ = ∑ _p ∈ P_h, (1 / (4 * (16 : ℝ) ^ e)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P_h, ((centRem h (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ d ∈ C.D, ((centRem h d : ℝ) / (d : ℝ)) ^ 2 := hsum1
  have hsol : 2 ≤ solCount D_set m r_target :=
    h_cm C rfl (by simp [C, CircleMethodData.x0, CircleMethodData.i0, x_fn]; exact hN_cm)
      (fun i hi => by dsimp only [C, x_fn]; rw [_root_.pow_succ']; ring)
      (fun b hb => by
        have : C.y0 = N ^ e := by simp [C, CircleMethodData.y0, CircleMethodData.y, CircleMethodData.i0, x_fn]
        rw [this]; exact hB_dvd_fact b hb)
      hα_lo hα_hi' h_hyp3
  have hr_lt_m : r_target < (m : ℤ) := by
    have h1 : (r_target : ℝ) / (m : ℝ) < w D_set := by
      exact (one_lt_div hr_div_pos).mp hα_gt1
    have h2 : (r_target : ℝ) / (m : ℝ) < 1 := by linarith [hwD_bounds.2]
    have h3 : (r_target : ℝ) < (m : ℝ) := (div_lt_one hm_pos_r).mp h2
    exact_mod_cast h3
  obtain ⟨D1, _, hD1_sub, _, _, hD1_w, _⟩ :=
    CircleMethodData.exists_two_subsets_of_solCount D_set m r_target hm_pos hD_pos
      (fun n hn => Finset.dvd_lcm hn) (by linarith [hwD_bounds.2]) hr_pos hr_lt_m hsol
  exact ⟨D1, hD1_sub, hD1_w⟩

/-! ### Property `P₁` for `A_d = {v ≥ 1 : v ≡ 1 [MOD d]}` and ALL Infinite APs -/

/-- Property `P₁` holds for `{v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d]}` for every `d ≥ 1`. -/
theorem P₁_modEq_one (d : ℕ) (hd : 0 < d) : P₁ {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d]} := by
  apply P₁_of_partition
  intro X Y hXne hYne hunion hdisj
  have hAd_diff : {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d]} \ {0} = {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d]} := by
    ext v; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
  rw [hAd_diff] at hunion
  -- Helper when one side `Y0` is finite (so `X0` is cofinite in `A_d`)
  have hfinite_side : ∀ X0 Y0 : Set ℕ, X0.Nonempty → Y0.Nonempty →
      X0 ∪ Y0 = {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d]} → Disjoint X0 Y0 → Y0.Finite →
      ∃ F G : Finset ℕ, F.Nonempty ∧ G.Nonempty ∧ (↑F : Set ℕ) ⊆ X0 ∧ (↑G : Set ℕ) ⊆ Y0 ∧ w F = w G := by
    intro X0 Y0 _hX0ne hY0ne hunion0 hdisj0 hY0fin
    let Yfin : Finset ℕ := hY0fin.toFinset
    let M_Y : ℕ := Yfin.sup id + 1
    have hX0_cofin : ∀ n : ℕ, 1 ≤ n → n ≡ 1 [MOD d] → M_Y ≤ n → n ∈ X0 := by
      intro n hn1 hnmod hnM
      have hnAd : n ∈ X0 ∪ Y0 := hunion0.symm ▸ ⟨hn1, hnmod⟩
      rcases hnAd with h | h
      · exact h
      · exfalso
        have hle : n ≤ Yfin.sup id := Finset.le_sup (f := id) (hY0fin.mem_toFinset.mpr h)
        omega
    by_cases hex_gt1 : ∃ y0 ∈ Y0, 1 < y0
    · -- Subcase 1a: some `y0 ∈ Y0` has `y0 > 1` (`1 / y0 ≤ 1 / 2`)!
      obtain ⟨y0, hy0, hy0_gt1⟩ := hex_gt1
      have hy0_Ad : 1 ≤ y0 ∧ y0 ≡ 1 [MOD d] := by
        have : y0 ∈ {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d]} := hunion0 ▸ Set.mem_union_right X0 hy0
        exact this
      let E0 : Finset ℕ := {1, y0}
      obtain ⟨D, hD_Ad, _hD_disj, hD_lo, hD_hi, hE0_dvd, hsolve⟩ :=
        circle_method_modEq_one d hd E0 (Finset.mem_insert_self 1 _)
          (fun b hb => by
            rcases Finset.mem_insert.mp hb with rfl | hb2
            · exact ⟨le_rfl, Nat.ModEq.refl 1⟩
            · rw [Finset.mem_singleton.mp hb2]; exact hy0_Ad)
          (1 / 4) (y0 : ℝ) (by norm_num) (by have : (2 : ℝ) ≤ (y0 : ℝ) := (by exact_mod_cast hy0_gt1); linarith) M_Y
      let m := D.lcm id
      have hy0_dvd : y0 ∣ m := hE0_dvd y0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y0))
      have hm_pos : 0 < m := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [Finset.lcm_eq_zero_iff] at h0
        rcases h0 with ⟨n, hn, hn0⟩; dsimp only [id] at hn0; have := (hD_Ad n hn).1; omega
      let r_target : ℤ := ((m / y0 : ℕ) : ℤ)
      have hr_eq : (r_target : ℝ) / (m : ℝ) = 1 / (y0 : ℝ) := by
        dsimp only [r_target]
        have hy0_ne : (y0 : ℝ) ≠ 0 := by positivity
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        rw [Int.cast_natCast, Nat.cast_div hy0_dvd hy0_ne]
        field_simp [hm_ne, hy0_ne]
      have hr_pos : 0 < r_target := by
        dsimp only [r_target]; exact Int.natCast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hm_pos hy0_dvd) (by omega))
      have hrew_div : w D / ((r_target : ℝ) / (m : ℝ)) = w D * (y0 : ℝ) := by
        rw [hr_eq]; field_simp [show (y0 : ℝ) ≠ 0 by positivity]
      have hα_lo : (1 + 1 / 4 : ℝ) ≤ w D / ((r_target : ℝ) / (m : ℝ)) := by
        rw [hrew_div]
        have : (2 : ℝ) ≤ (y0 : ℝ) := by exact_mod_cast hy0_gt1
        nlinarith
      have hα_hi' : w D / ((r_target : ℝ) / (m : ℝ)) ≤ (y0 : ℝ) := by
        rw [hrew_div]; nlinarith
      obtain ⟨D', hD'_sub, hD'_w⟩ := hsolve r_target hr_pos hα_lo hα_hi'
      have hD'_ne : D'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hD'_w
        rw [hr_eq] at hD'_w; simp [w] at hD'_w
        have : (0 : ℝ) < 1 / (y0 : ℝ) := by positivity
        linarith
      refine ⟨D', {y0}, hD'_ne, Finset.singleton_nonempty y0, ?_, by simp [hy0], ?_⟩
      · intro n hn
        have h := hD_Ad n (hD'_sub hn)
        exact hX0_cofin n h.1 h.2.1 h.2.2
      · rw [hD'_w, hr_eq]; simp [w]
    · -- Subcase 1b: `Y0 = {1}`!
      push Not at hex_gt1
      have h1_mem_Y0 : 1 ∈ Y0 := by
        obtain ⟨y0, hy0⟩ := hY0ne
        have hy0_Ad : y0 ∈ {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d]} := hunion0 ▸ Set.mem_union_right X0 hy0
        have hy1 : 1 ≤ y0 := hy0_Ad.1
        have hy_le : y0 ≤ 1 := hex_gt1 y0 hy0
        have : y0 = 1 := by omega
        rwa [← this]
      have hX0_all : ∀ n : ℕ, 1 < n → n ≡ 1 [MOD d] → n ∈ X0 := by
        intro n hn1 hnmod
        rcases (hunion0.symm ▸ ⟨by omega, hnmod⟩ : n ∈ X0 ∪ Y0) with h | h
        · exact h
        · have := hex_gt1 n h; omega
      -- Find a finite `X_pre ⊆ {n > 1 : n ≡ 1 [MOD d]}` with `1 / 2 ≤ w X_pre ≤ 5 / 6`!
      have hex_Xpre : ∃ X_pre : Finset ℕ, (∀ n ∈ X_pre, 1 < n ∧ n ≡ 1 [MOD d]) ∧
          (1 / 2 : ℝ) ≤ w X_pre ∧ w X_pre ≤ 5 / 6 := by
        by_cases hd1 : d = 1
        · subst hd1
          refine ⟨{2}, fun n hn => by rw [Finset.mem_singleton.mp hn]; exact ⟨by omega, Nat.modEq_one⟩, ?_, ?_⟩
          · simp [w]
          · simp [w]; norm_num
        · -- `d ≥ 2`: every `1 + k * d` (`k ≥ 1`) is `≥ 3`, so `1 / n ≤ 1 / 3 = 5 / 6 - 1 / 2`!
          have hd2 : 2 ≤ d := by omega
          -- `∑_{k = 1}^{2^r} 1 / k ≥ 1 + r / 2`, and `1 + k * d ≤ 2 * k * d`, so `∑ 1 / (1 + k * d) ≥ r / (4 * d)`!
          obtain ⟨r, hr⟩ := exists_nat_gt (4 * (d : ℝ))
          let K := 2 ^ r
          let F_ap : Finset ℕ := (Finset.Icc 1 K).image (fun k => 1 + k * d)
          have hwF_ge : (5 / 6 : ℝ) ≤ w F_ap := by
            have hharm : ∀ m : ℕ, (1 : ℝ) + (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
              intro m; induction m with
              | zero => simp
              | succ m ihm =>
                have hsplit : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
                    Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Ioc (2 ^ m) (2 ^ (m + 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
                  have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ two_pos; omega
                have hdj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Ioc (2 ^ m) (2 ^ (m + 1))) := by
                  rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
                rw [hsplit, Finset.sum_union hdj]
                have htail : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
                  have hcard : (Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
                    rw [Nat.card_Ioc, pow_succ]; omega
                  calc (1 / 2 : ℝ)
                      = ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
                        rw [pow_succ]; push_cast; field_simp
                    _ = ∑ _k ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
                        rw [Finset.sum_const, hcard, nsmul_eq_mul]
                    _ ≤ ∑ k ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) :=
                        Finset.sum_le_sum fun k hk => by
                          rw [Finset.mem_Ioc] at hk
                          have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk.1
                          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk.2)
                have hcast : ((m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 / 2 := by push_cast; ring
                linarith
            have hinj_ap : Set.InjOn (fun k => 1 + k * d) (Finset.Icc 1 K : Set ℕ) := fun a _ b _ h =>
              Nat.eq_of_mul_eq_mul_right hd (by dsimp only at h; omega)
            have h1 : (1 / (2 * (d : ℝ))) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ w F_ap := by
              unfold w
              rw [Finset.sum_image (fun a ha b hb h => hinj_ap ha hb h), Finset.mul_sum]
              refine Finset.sum_le_sum fun k hk => ?_
              rw [Finset.mem_Icc] at hk
              have hle : 1 + k * d ≤ 2 * d * k := by nlinarith
              have hle_r : ((1 + k * d : ℕ) : ℝ) ≤ 2 * (d : ℝ) * (k : ℝ) := by exact_mod_cast hle
              calc (1 / (2 * (d : ℝ))) * (1 / (k : ℝ))
                  = 1 / (2 * (d : ℝ) * (k : ℝ)) := by ring
                _ ≤ 1 / ((1 + k * d : ℕ) : ℝ) := one_div_le_one_div_of_le (by positivity) hle_r
            have h2 := mul_le_mul_of_nonneg_left (hharm r) (by positivity : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)))
            have h3 : (1 : ℝ) ≤ (1 / (2 * (d : ℝ))) * (1 + (r : ℝ) / 2) := by
              rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; linarith
            linarith
          have hsmall_ap : ∀ b ∈ F_ap, 0 < b ∧ (1 : ℝ) / (b : ℝ) ≤ (5 / 6 : ℝ) - 1 / 2 := by
            intro b hb
            rcases Finset.mem_image.mp hb with ⟨k, hk, rfl⟩
            rw [Finset.mem_Icc] at hk
            have hb3 : 3 ≤ 1 + k * d := by nlinarith
            refine ⟨by omega, ?_⟩
            have h1 : (1 : ℝ) / ((1 + k * d : ℕ) : ℝ) ≤ 1 / 3 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb3)
            linarith
          obtain ⟨X_pre, hXpre_sub, hL, hU⟩ :=
            greedy_subset_interval (L := 1 / 2) (U := 5 / 6) (by norm_num) (by norm_num) hsmall_ap hwF_ge
          refine ⟨X_pre, fun n hn => ?_, hL, hU⟩
          rcases Finset.mem_image.mp (hXpre_sub hn) with ⟨k, hk, rfl⟩
          rw [Finset.mem_Icc] at hk
          refine ⟨by nlinarith, ?_⟩
          rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      obtain ⟨X_pre, hXpre_Ad, hXpre_lo, hXpre_hi⟩ := hex_Xpre
      have h1_not_Xpre : 1 ∉ X_pre := fun h => by have := (hXpre_Ad 1 h).1; omega
      let E0 : Finset ℕ := insert 1 X_pre
      obtain ⟨D, hD_Ad, hD_disj, hD_lo, hD_hi, hE0_dvd, hsolve⟩ :=
        circle_method_modEq_one d hd E0 (Finset.mem_insert_self 1 _)
          (fun b hb => by
            rcases Finset.mem_insert.mp hb with rfl | hb2
            · exact ⟨le_rfl, Nat.ModEq.refl 1⟩
            · have := hXpre_Ad b hb2; exact ⟨by omega, this.2⟩)
          (1 / 4) 6 (by norm_num) (by norm_num) 2
      let m := D.lcm id
      have hm_pos : 0 < m := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [Finset.lcm_eq_zero_iff] at h0
        rcases h0 with ⟨n, hn, hn0⟩; dsimp only [id] at hn0; have := (hD_Ad n hn).1; omega
      let r_target : ℤ := (m : ℤ) - ∑ x ∈ X_pre, ((m / x : ℕ) : ℤ)
      have hr_eq : (r_target : ℝ) / (m : ℝ) = 1 - w X_pre := by
        dsimp only [r_target]
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hsum_w : (∑ x ∈ X_pre, ((m / x : ℕ) : ℝ)) / (m : ℝ) = w X_pre := by
          unfold w; rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx_pos : 0 < x := by have := (hXpre_Ad x hx).1; omega
          have hx_ne : (x : ℝ) ≠ 0 := by positivity
          have hx_dvd : x ∣ m := hE0_dvd x (Finset.mem_insert_of_mem hx)
          rw [Nat.cast_div hx_dvd hx_ne]
          field_simp [hm_ne, hx_ne]
        rw [Int.cast_sub, Int.cast_sum, sub_div, Int.cast_natCast, div_self hm_ne]
        simp only [Int.cast_natCast]
        rw [hsum_w]
      have hr_pos : 0 < r_target := by
        have h1 : 0 < (r_target : ℝ) / (m : ℝ) := by rw [hr_eq]; linarith
        have h2 : 0 < (r_target : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hm_pos)).mp h1
        exact_mod_cast h2
      have hα_lo : (1 + 1 / 4 : ℝ) ≤ w D / ((r_target : ℝ) / (m : ℝ)) := by
        rw [hr_eq, le_div_iff₀ (by linarith)]; linarith
      have hα_hi' : w D / ((r_target : ℝ) / (m : ℝ)) ≤ 6 := by
        rw [hr_eq, div_le_iff₀ (by linarith)]; linarith
      obtain ⟨D', hD'_sub, hD'_w⟩ := hsolve r_target hr_pos hα_lo hα_hi'
      have hdisj_XD' : Disjoint X_pre D' := by
        rw [Finset.disjoint_left]; intro x hxX hxD'
        exact Finset.disjoint_left.mp hD_disj (hD'_sub hxD') (Finset.mem_insert_of_mem hxX)
      have hXpre_ne : X_pre.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hXpre_lo; simp [w] at hXpre_lo; linarith
      refine ⟨X_pre ∪ D', {1}, hXpre_ne.mono Finset.subset_union_left, Finset.singleton_nonempty 1, ?_, by simp [h1_mem_Y0], ?_⟩
      · intro n hn
        rcases Finset.mem_union.mp hn with h | h
        · exact hX0_all n (hXpre_Ad n h).1 (hXpre_Ad n h).2
        · have hD := hD_Ad n (hD'_sub h)
          exact hX0_all n (by omega) hD.2.1
      · rw [w_union_disjoint hdisj_XD', hD'_w, hr_eq]; simp [w]
  -- Case split on finiteness of `X` and `Y`!
  by_cases hYfin : Y.Finite
  · exact hfinite_side X Y hXne hYne hunion hdisj hYfin
  · by_cases hXfin : X.Finite
    · obtain ⟨F, G, hFne, hGne, hFsub, hGsub, hw⟩ :=
        hfinite_side Y X hYne hXne (by rwa [Set.union_comm]) hdisj.symm hXfin
      exact ⟨G, F, hGne, hFne, hGsub, hFsub, hw.symm⟩
    · -- Case 2: BOTH `X` and `Y` are INFINITE!
      have hXinf : X.Infinite := hXfin
      have hYinf : Y.Infinite := hYfin
      obtain ⟨x0, hx0, hx0_gt⟩ := hXinf.exists_gt 10
      obtain ⟨y0, hy0, hy0_gt⟩ := hYinf.exists_gt 10
      have hx0_Ad : 1 ≤ x0 ∧ x0 ≡ 1 [MOD d] := by
        have : x0 ∈ {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d]} := hunion ▸ Set.mem_union_left Y hx0
        exact this
      have hy0_Ad : 1 ≤ y0 ∧ y0 ≡ 1 [MOD d] := by
        have : y0 ∈ {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d]} := hunion ▸ Set.mem_union_right X hy0
        exact this
      let E0 : Finset ℕ := {1, x0, y0}
      let α_hi : ℝ := max (x0 : ℝ) (y0 : ℝ)
      have hα_hi_ge : (1 + 1 / 4 : ℝ) ≤ α_hi := by
        have : (10 : ℝ) < (x0 : ℝ) := by exact_mod_cast hx0_gt
        have : (x0 : ℝ) ≤ α_hi := le_max_left _ _
        linarith
      obtain ⟨D, hD_Ad, hD_disj, hD_lo, hD_hi, hE0_dvd, hsolve⟩ :=
        circle_method_modEq_one d hd E0 (Finset.mem_insert_self 1 _)
          (fun b hb => by
            rcases Finset.mem_insert.mp hb with rfl | hb2
            · exact ⟨le_rfl, Nat.ModEq.refl 1⟩
            · rcases Finset.mem_insert.mp hb2 with rfl | hb3
              · exact hx0_Ad
              · rw [Finset.mem_singleton.mp hb3]; exact hy0_Ad)
          (1 / 4) α_hi (by norm_num) hα_hi_ge 2
      -- Symmetric helper once `w (D ∩ Y0) ≤ w D / 2`!
      classical
      have hboth_inf : ∀ (X0 Y0 : Set ℕ) (b0 : ℕ),
          X0 ∪ Y0 = {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d]} → Disjoint X0 Y0 →
          b0 ∈ Y0 → b0 ∈ E0 → 10 < b0 → (b0 : ℝ) ≤ α_hi →
          w (D.filter (· ∈ Y0)) ≤ w D / 2 →
          ∃ F G : Finset ℕ, F.Nonempty ∧ G.Nonempty ∧ (↑F : Set ℕ) ⊆ X0 ∧ (↑G : Set ℕ) ⊆ Y0 ∧ w F = w G := by
        intro X0 Y0 b0 hunion0 hdisj0 hb0Y hb0E hb0_gt hb0_le hwDY_le
        let D_Y := D.filter (· ∈ Y0)
        let m := D.lcm id
        have hm_pos : 0 < m := by
          refine Nat.pos_of_ne_zero fun h0 => ?_
          rw [Finset.lcm_eq_zero_iff] at h0
          rcases h0 with ⟨n, hn, hn0⟩; dsimp only [id] at hn0; have := (hD_Ad n hn).1; omega
        have hb0_dvd : b0 ∣ m := hE0_dvd b0 hb0E
        let r_target : ℤ := (∑ y ∈ D_Y, ((m / y : ℕ) : ℤ)) + ((m / b0 : ℕ) : ℤ)
        have hr_eq : (r_target : ℝ) / (m : ℝ) = w D_Y + 1 / (b0 : ℝ) := by
          dsimp only [r_target]
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          have hb0_ne : (b0 : ℝ) ≠ 0 := by positivity
          have hsum_w : (∑ y ∈ D_Y, ((m / y : ℕ) : ℝ)) / (m : ℝ) = w D_Y := by
            unfold w; rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyD : y ∈ D := (Finset.mem_filter.mp hy).1
            have hy_pos : 0 < y := (hD_Ad y hyD).1
            have hy_ne : (y : ℝ) ≠ 0 := by positivity
            have hy_dvd : y ∣ m := Finset.dvd_lcm hyD
            rw [Nat.cast_div hy_dvd hy_ne]
            field_simp [hm_ne, hy_ne]
          rw [Int.cast_add, Int.cast_sum, add_div]
          simp only [Int.cast_natCast]
          rw [hsum_w, Nat.cast_div hb0_dvd hb0_ne]
          field_simp [hm_ne, hb0_ne]
        have hr_pos : 0 < r_target := by
          have h1 : 0 < (r_target : ℝ) / (m : ℝ) := by
            rw [hr_eq]; have : (0 : ℝ) < 1 / (b0 : ℝ) := by positivity
            linarith [w_nonneg D_Y]
          have h2 : 0 < (r_target : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hm_pos)).mp h1
          exact_mod_cast h2
        have htarget_pos : 0 < w D_Y + 1 / (b0 : ℝ) := by
          have : (0 : ℝ) < 1 / (b0 : ℝ) := by positivity
          linarith [w_nonneg D_Y]
        have hα_lo : (1 + 1 / 4 : ℝ) ≤ w D / ((r_target : ℝ) / (m : ℝ)) := by
          rw [hr_eq, le_div_iff₀ htarget_pos]
          have hb10 : (1 : ℝ) / (b0 : ℝ) ≤ 1 / 10 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb0_gt.le)
          linarith
        have hα_hi' : w D / ((r_target : ℝ) / (m : ℝ)) ≤ α_hi := by
          rw [hr_eq, div_le_iff₀ htarget_pos]
          have h1 : (1 : ℝ) ≤ (b0 : ℝ) * (w D_Y + 1 / (b0 : ℝ)) := by
            have hb_pos : (0 : ℝ) < (b0 : ℝ) := by positivity
            have hmul : (b0 : ℝ) * (w D_Y + 1 / (b0 : ℝ)) = (b0 : ℝ) * w D_Y + 1 := by
              field_simp [hb_pos.ne']
            have : 0 ≤ (b0 : ℝ) * w D_Y := mul_nonneg hb_pos.le (w_nonneg D_Y)
            linarith
          have h2 : (b0 : ℝ) * (w D_Y + 1 / (b0 : ℝ)) ≤ α_hi * (w D_Y + 1 / (b0 : ℝ)) :=
            mul_le_mul_of_nonneg_right hb0_le htarget_pos.le
          linarith
        obtain ⟨D', hD'_sub, hD'_w⟩ := hsolve r_target hr_pos hα_lo hα_hi'
        rw [hr_eq] at hD'_w
        let F := D' \ D_Y
        let G := insert b0 (D_Y \ D')
        have hb0_notD : b0 ∉ D := fun h => Finset.disjoint_left.mp hD_disj h hb0E
        have hb0_notGtail : b0 ∉ D_Y \ D' := fun h => hb0_notD (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
        have hwFG : w F = w G := by
          have hG_w : w G = 1 / (b0 : ℝ) + w (D_Y \ D') := by
            dsimp only [G]; unfold w; exact Finset.sum_insert hb0_notGtail
          have h1 : w F + w (D' ∩ D_Y) = w D' := by
            dsimp only [F]; rw [← w_union_disjoint (Finset.disjoint_sdiff_inter D' D_Y), Finset.sdiff_union_inter]
          have h2 : w (D_Y \ D') + w (D_Y ∩ D') = w D_Y := by
            rw [← w_union_disjoint (Finset.disjoint_sdiff_inter D_Y D'), Finset.sdiff_union_inter]
          rw [Finset.inter_comm] at h2
          linarith
        have hG_ne : G.Nonempty := Finset.insert_nonempty _ _
        have hF_ne : F.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hwFG
          have hG_pos : 0 < w G := by
            have h1 : (1 : ℝ) / (b0 : ℝ) ≤ w G := by
              unfold w
              exact Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
                (fun n _ => div_nonneg zero_le_one (Nat.cast_nonneg n)) (Finset.mem_insert_self b0 _)
            have : (0 : ℝ) < 1 / (b0 : ℝ) := by positivity
            linarith
          have hw0 : w ∅ = 0 := by unfold w; simp
          rw [hw0] at hwFG; linarith
        have hF_sub : (↑F : Set ℕ) ⊆ X0 := by
          intro n hn
          have ⟨hnD', hnNotY⟩ := Finset.mem_sdiff.mp hn
          have hnD : n ∈ D := hD'_sub hnD'
          have hnAd : n ∈ X0 ∪ Y0 := hunion0.symm ▸ ⟨(hD_Ad n hnD).1, (hD_Ad n hnD).2.1⟩
          rcases hnAd with h | h
          · exact h
          · exact absurd (Finset.mem_filter.mpr ⟨hnD, h⟩) hnNotY
        have hG_sub : (↑G : Set ℕ) ⊆ Y0 := by
          intro n hn
          rcases Finset.mem_insert.mp hn with rfl | hn2
          · exact hb0Y
          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn2).1).2
        exact ⟨F, G, hF_ne, hG_ne, hF_sub, hG_sub, hwFG⟩
      classical
      have hD_part : w (D.filter (· ∈ X)) + w (D.filter (· ∈ Y)) = w D := by
        have hdj : Disjoint (D.filter (· ∈ X)) (D.filter (· ∈ Y)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          exact Set.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hun : D.filter (· ∈ X) ∪ D.filter (· ∈ Y) = D := by
          ext n; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hn
            have hnAd : n ∈ X ∪ Y := hunion.symm ▸ ⟨(hD_Ad n hn).1, (hD_Ad n hn).2.1⟩
            rcases hnAd with h | h
            · exact Or.inl ⟨hn, h⟩
            · exact Or.inr ⟨hn, h⟩
        rw [← w_union_disjoint hdj, hun]
      rcases le_total (w (D.filter (· ∈ Y))) (w (D.filter (· ∈ X))) with hle | hle
      · exact hboth_inf X Y y0 hunion hdisj hy0
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self y0)))
          hy0_gt (le_max_right _ _) (by linarith)
      · obtain ⟨F, G, hFne, hGne, hFsub, hGsub, hw⟩ :=
          hboth_inf Y X x0 (by rwa [Set.union_comm]) hdisj.symm hx0
            (Finset.mem_insert_of_mem (Finset.mem_insert_self x0 _))
            hx0_gt (le_max_left _ _) (by linarith)
        exact ⟨G, F, hGne, hFne, hGsub, hFsub, hw.symm⟩

/-! ### Main Theorems: All Infinite Arithmetic Progressions, `Set.univ`, and Odd Integers -/

/-- **Erdős Problem #318 Main Theorem (Sattler 1982b; Erdős–Straus 1975):**
Every infinite arithmetic progression has property `P₁`. -/
theorem erdos_318_infinite_AP {A : Set ℕ} (hA : IsAPOfLength A ⊤) : P₁ A := by
  rcases hA with ⟨a, d, hcard, rfl⟩
  -- Rewrite `{a + n • d | (n : ℕ) (_ : (n : ℕ∞) < ⊤)}` as `{a + n * d | n : ℕ}`
  have hset_eq : {x : ℕ | ∃ (n : ℕ) (_ : (n : ℕ∞) < ⊤), a + n • d = x} =
      {x : ℕ | ∃ n : ℕ, a + n * d = x} := by
    ext x; simp [smul_eq_mul]
  rw [hset_eq] at hcard ⊢
  have hd_pos : 0 < d := by
    by_contra h0; push Not at h0
    have hd0 : d = 0 := by omega
    subst hd0
    have hsing : {x : ℕ | ∃ n : ℕ, a + n * 0 = x} = {a} := by
      ext x; simp [eq_comm]
    have hcard1 : ENat.card ({a} : Set ℕ) = 1 := by simp
    rw [hsing, hcard1] at hcard
    exact absurd hcard (by decide)
  by_cases ha0 : a = 0
  · subst ha0
    -- `{0 + n * d | n : ℕ} = (d * ·) '' Set.univ`!
    have hscale : {x : ℕ | ∃ n : ℕ, 0 + n * d = x} = (fun n => d * n) '' Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, zero_add]
      exact ⟨fun ⟨n, hn⟩ => ⟨n, by linarith⟩, fun ⟨n, hn⟩ => ⟨n, by linarith⟩⟩
    rw [hscale]
    apply P₁_of_scale hd_pos
    -- `Set.univ \ {0} = {v | 1 ≤ v ∧ v ≡ 1 [MOD 1]} \ {0}`!
    have huniv : P₁ {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD 1]} := P₁_modEq_one 1 one_pos
    intro f hne1 hne_neg1 hrange
    have heq : ({v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD 1]} : Set ℕ) \ {0} = Set.univ \ {0} := by
      ext v; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨⟨by omega, Nat.modEq_one⟩, h⟩⟩
    have hne1' : f ∘ (Subtype.val : (({v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD 1]} : Set ℕ) \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) := by
      intro h; apply hne1; funext ⟨n, hn⟩; exact congr_fun h ⟨n, heq.symm ▸ hn⟩
    have hne_neg1' : f ∘ (Subtype.val : (({v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD 1]} : Set ℕ) \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1) := by
      intro h; apply hne_neg1; funext ⟨n, hn⟩; exact congr_fun h ⟨n, heq.symm ▸ hn⟩
    obtain ⟨S, hSne, hSsub, hSsum⟩ := huniv f hne1' hne_neg1' hrange
    exact ⟨S, hSne, heq ▸ hSsub, hSsum⟩
  · -- `0 < a`: divide by `g = Nat.gcd a d` via `P₁_of_scale`!
    have ha_pos : 0 < a := by omega
    let g := Nat.gcd a d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d ha_pos
    let a' := a / g
    let d' := d / g
    have ha'g : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a d)
    have hd'g : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right a d)
    have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left a d)) hg_pos
    have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_right a d)) hg_pos
    have hcop : Nat.Coprime a' d' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hscale : {x : ℕ | ∃ n : ℕ, a + n * d = x} =
        (fun n => g * n) '' {x : ℕ | ∃ n : ℕ, a' + n * d' = x} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨a' + n * d', ⟨n, rfl⟩, by rw [mul_add, ha'g, ← mul_assoc, mul_comm g n, mul_assoc, hd'g]⟩
      · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, by rw [mul_add, ha'g, ← mul_assoc, mul_comm g n, mul_assoc, hd'g]⟩
    rw [hscale]
    apply P₁_of_scale hg_pos
    -- Prove `P₁ A'` where `A' = {a' + n * d' | n : ℕ}` with `Nat.Coprime a' d'`!
    let A' : Set ℕ := {x : ℕ | ∃ n : ℕ, a' + n * d' = x}
    have h0_not_A' : (0 : ℕ) ∉ A' := by
      rintro ⟨n, hn⟩; omega
    have hA'_diff : A' \ {0} = A' := Set.sdiff_singleton_eq_self h0_not_A'
    have hA'_mul : ∀ m ∈ A', ∀ v : ℕ, 1 ≤ v → v ≡ 1 [MOD d'] → m * v ∈ A' := by
      rintro m ⟨k, rfl⟩ v hv1 hvmod
      have hsub : d' ∣ (v - 1) := by
        have h1 := (Nat.modEq_iff_dvd' hv1).mp hvmod.symm
        exact h1
      rcases hsub with ⟨j, hj⟩
      have hv_eq : v = 1 + j * d' := by rw [mul_comm] at hj; omega
      refine ⟨k + (a' + k * d') * j, ?_⟩
      rw [hv_eq]; ring
    intro f hne1 hne_neg1 hrange
    have hf_val : ∀ n, f n = 1 ∨ f n = -1 := fun n => by
      have := hrange ⟨n, rfl⟩
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    -- Since `f` is nonconstant on `A'`, there exist `x0, y0 ∈ A'` with `f x0 ≠ f y0`!
    have hex_diff : ∃ x0 ∈ A', ∃ y0 ∈ A', f x0 ≠ f y0 := by
      have hex_pos : ∃ x0 ∈ A', f x0 = 1 := by
        by_contra hall; push Not at hall
        apply hne_neg1; funext ⟨n, hn⟩
        have hnA : n ∈ A' := hn.1
        rcases hf_val n with h1 | hm1
        · exact absurd h1 (hall n hnA)
        · exact hm1
      have hex_neg : ∃ y0 ∈ A', f y0 = -1 := by
        by_contra hall; push Not at hall
        apply hne1; funext ⟨n, hn⟩
        have hnA : n ∈ A' := hn.1
        rcases hf_val n with h1 | hm1
        · exact h1
        · exact absurd hm1 (hall n hnA)
      obtain ⟨x0, hx0, hfx0⟩ := hex_pos
      obtain ⟨y0, hy0, hfy0⟩ := hex_neg
      exact ⟨x0, hx0, y0, hy0, by linarith⟩
    -- Check if for some `m ∈ A'`, `v ↦ f (m * v)` is nonconstant on `A_{d'}`!
    let Ad' : Set ℕ := {v : ℕ | 1 ≤ v ∧ v ≡ 1 [MOD d']}
    by_cases hnonconst : ∃ m ∈ A', ∃ v1 ∈ Ad', ∃ v2 ∈ Ad', f (m * v1) ≠ f (m * v2)
    · obtain ⟨m, hmA, v1, hv1, v2, hv2, hfm_ne⟩ := hnonconst
      have hm_pos : 0 < m := by rcases hmA with ⟨k, rfl⟩; omega
      let fm : ℕ → ℝ := fun v => f (m * v)
      have hfm_range : Set.range fm ⊆ {1, -1} := by
        rintro y ⟨v, rfl⟩; exact hrange ⟨m * v, rfl⟩
      have hfm_ne1 : fm ∘ (Subtype.val : (Ad' \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) := by
        intro h
        have h1 : fm v1 = 1 := congr_fun h ⟨v1, hv1, by have := hv1.1; simp only [Set.mem_singleton_iff]; omega⟩
        have h2 : fm v2 = 1 := congr_fun h ⟨v2, hv2, by have := hv2.1; simp only [Set.mem_singleton_iff]; omega⟩
        exact hfm_ne (h1.trans h2.symm)
      have hfm_neg1 : fm ∘ (Subtype.val : (Ad' \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1) := by
        intro h
        have h1 : fm v1 = -1 := congr_fun h ⟨v1, hv1, by have := hv1.1; simp only [Set.mem_singleton_iff]; omega⟩
        have h2 : fm v2 = -1 := congr_fun h ⟨v2, hv2, by have := hv2.1; simp only [Set.mem_singleton_iff]; omega⟩
        exact hfm_ne (h1.trans h2.symm)
      obtain ⟨T, hTne, hTsub, hTsum⟩ := P₁_modEq_one d' hd'_pos fm hfm_ne1 hfm_neg1 hfm_range
      refine ⟨T.image (m * ·), hTne.image _, ?_, ?_⟩
      · intro n hn
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hn) with ⟨v, hv, rfl⟩
        have hvAd : v ∈ Ad' := (hTsub hv).1
        exact ⟨hA'_mul m hmA v hvAd.1 hvAd.2, by
          simp only [Set.mem_singleton_iff]
          exact mul_ne_zero hm_pos.ne' (by have := hvAd.1; omega)⟩
      · rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm_pos h)]
        have hrew : ∑ v ∈ T, f (m * v) / ((m * v : ℕ) : ℝ) = (1 / (m : ℝ)) * ∑ v ∈ T, fm v / (v : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by dsimp only [fm]; push_cast; ring
        rw [hrew, hTsum, mul_zero]
    · -- Otherwise `f (m * v) = f m` for all `m ∈ A'` and `v ∈ Ad'`, contradicting `hex_diff`!
      exfalso
      push Not at hnonconst
      have hconst : ∀ m ∈ A', ∀ v ∈ Ad', f (m * v) = f m := fun m hm v hv => by
        have h1_mem : (1 : ℕ) ∈ Ad' := ⟨le_rfl, Nat.ModEq.refl 1⟩
        simpa using hnonconst m hm v hv 1 h1_mem
      -- Pick `c ≥ 1` with `a' * c ≡ 1 [MOD d']`!
      let c : ℕ := if d' = 1 then 1 else a' ^ (Nat.totient d' - 1)
      have hc_pos : 1 ≤ c := by
        dsimp only [c]; split_ifs
        · exact le_rfl
        · exact pow_pos ha'_pos _
      have hac_mod : a' * c ≡ 1 [MOD d'] := by
        dsimp only [c]; split_ifs with hd1
        · rw [hd1]; exact Nat.modEq_one
        · have hphi : 1 ≤ Nat.totient d' := Nat.totient_pos.mpr hd'_pos
          have heq : a' * a' ^ (Nat.totient d' - 1) = a' ^ Nat.totient d' := by
            rw [← _root_.pow_succ', show Nat.totient d' - 1 + 1 = Nat.totient d' by omega]
          rw [heq]; exact Nat.ModEq.pow_totient hcop
      obtain ⟨x0, hx0, y0, hy0, hxy_ne⟩ := hex_diff
      have hcx0 : c * x0 ∈ Ad' := by
        rcases hx0 with ⟨k, rfl⟩
        refine ⟨Nat.mul_pos hc_pos (by omega), ?_⟩
        have h1 : c * (a' + k * d') ≡ c * a' [MOD d'] :=
          Nat.ModEq.mul_left c (by rw [Nat.ModEq, Nat.add_mul_mod_self_right])
        rw [mul_comm c a'] at h1
        exact h1.trans hac_mod
      have hcy0 : c * y0 ∈ Ad' := by
        rcases hy0 with ⟨k, rfl⟩
        refine ⟨Nat.mul_pos hc_pos (by omega), ?_⟩
        have h1 : c * (a' + k * d') ≡ c * a' [MOD d'] :=
          Nat.ModEq.mul_left c (by rw [Nat.ModEq, Nat.add_mul_mod_self_right])
        rw [mul_comm c a'] at h1
        exact h1.trans hac_mod
      have hfx : f x0 = f (x0 * (c * y0)) := (hconst x0 hx0 (c * y0) hcy0).symm
      have hfy : f y0 = f (y0 * (c * x0)) := (hconst y0 hy0 (c * x0) hcx0).symm
      have hmul_eq : x0 * (c * y0) = y0 * (c * x0) := by ring
      exact hxy_ne (by rw [hfx, hfy, hmul_eq])

/-- **Erdős Problem #318 Corollary (Erdős–Straus 1975):** `Set.univ` has property `P₁`. -/
theorem erdos_318_univ : P₁ Set.univ := by
  apply erdos_318_infinite_AP
  refine ⟨0, 1, ?_, ?_⟩
  · have : Infinite (Set.univ : Set ℕ) := Set.infinite_coe_iff.mpr Set.infinite_univ
    exact ENat.card_eq_top_of_infinite
  · ext n; simp [smul_eq_mul]

/-- **Erdős Problem #318 Corollary (Erdős–Straus 1975; Sattler 1975):**
The set of odd natural numbers has property `P₁`. -/
theorem erdos_318_odd : P₁ {n : ℕ | Odd n} := by
  apply erdos_318_infinite_AP
  refine ⟨1, 2, ?_, ?_⟩
  · have : Infinite ({n : ℕ | Odd n} : Set ℕ) := Set.infinite_coe_iff.mpr
      (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
        (fun a b h => by dsimp only at h; omega) fun k => ⟨k, rfl⟩)
    exact ENat.card_eq_top_of_infinite
  · ext n
    simp only [Set.mem_ofPred_eq, smul_eq_mul, ENat.natCast_lt_top, exists_true_left]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

end JSP000264

