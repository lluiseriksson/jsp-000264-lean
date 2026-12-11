import JSP000264.Defs

open Filter Set Finset Nat Real
open scoped Nat

namespace JSP000264

/-! ### Elementary Chebyshev lower bound for primes in `(n, 2n]` -/

/-- The central binomial coefficient factored into primes `≤ 2n/3` and primes in `(n, 2n]`. -/
lemma centralBinom_le_prod_dyadic_primes {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  have hcb : n.centralBinom = ∏ p ∈ Finset.range (2 * n + 1), f p :=
    n.prod_pow_factorization_centralBinom.symm
  let P_all := (Finset.range (2 * n + 1)).filter Nat.Prime
  have hfilt : ∏ p ∈ P_all, f p = ∏ p ∈ Finset.range (2 * n + 1), f p := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
  let P_lo := P_all.filter (· ≤ 2 * n / 3)
  let P_mid := P_all.filter fun p => 2 * n / 3 < p ∧ p ≤ n
  let P_hi := P_all.filter (n < ·)
  have hpart : P_all = P_lo ∪ P_mid ∪ P_hi := by
    ext p; simp only [P_lo, P_mid, P_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp; by_cases h1 : p ≤ 2 * n / 3
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : p ≤ n
        · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
        · exact Or.inr ⟨hp, by omega⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint P_lo P_mid := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P_lo, P_mid, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (P_lo ∪ P_mid) P_hi := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P_lo, P_mid, P_hi, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hmid : ∏ p ∈ P_mid, f p = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    simp only [P_mid, P_all, Finset.mem_filter, Finset.mem_range] at hp
    dsimp only [f]
    have hlt : 2 * n < 3 * p := by omega
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp.2.2 hlt, pow_zero]
  -- Bound `P_lo` identically to `Bertrand.centralBinom_le_of_no_bertrand_prime`
  have hlo : ∏ p ∈ P_lo, f p ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    have hP_lo_eq : P_lo = (Finset.range (2 * n / 3 + 1)).filter Nat.Prime := by
      ext p; simp only [P_lo, P_all, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨⟨_, hp⟩, hle⟩ => ⟨by omega, hp⟩, fun ⟨hlt, hp⟩ => ⟨⟨by omega, hp⟩, by omega⟩⟩
    rw [hP_lo_eq, ← Finset.prod_filter_mul_prod_filter_not _ (· ≤ Nat.sqrt (2 * n))]
    refine Nat.mul_le_mul ?_ ?_
    · calc ∏ p ∈ (Finset.range (2 * n / 3 + 1)).filter Nat.Prime |>.filter (· ≤ Nat.sqrt (2 * n)), f p
          ≤ ∏ _p ∈ (Finset.range (2 * n / 3 + 1)).filter Nat.Prime |>.filter (· ≤ Nat.sqrt (2 * n)), (2 * n) :=
            Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
        _ = (2 * n) ^ ((Finset.range (2 * n / 3 + 1)).filter Nat.Prime |>.filter (· ≤ Nat.sqrt (2 * n))).card :=
            Finset.prod_const _
        _ ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
            have hIcc : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
              rw [Nat.card_Icc, Nat.add_sub_cancel]
            refine Nat.pow_le_pow_right n2_pos ((Finset.card_le_card fun x hx => ?_).trans hIcc.le)
            simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
            exact ⟨hx.1.2.one_lt.le, hx.2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      calc ∏ p ∈ (Finset.range (2 * n / 3 + 1)).filter Nat.Prime |>.filter (fun x => ¬ x ≤ Nat.sqrt (2 * n)), f p
          ≤ ∏ p ∈ (Finset.range (2 * n / 3 + 1)).filter Nat.Prime |>.filter (fun x => ¬ x ≤ Nat.sqrt (2 * n)), p :=
            Finset.prod_le_prod fun p hp => by
              simp only [Finset.mem_filter] at hp
              have hle1 : n.centralBinom.factorization p ≤ 1 :=
                Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hp.2))
              exact (Nat.pow_le_pow_right hp.1.2.one_lt.le hle1).trans (pow_one p).le
        _ ≤ primorial (2 * n / 3) := by
            unfold primorial
            refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun p hp _ => by
              simp only [Finset.mem_filter] at hp
              exact hp.2.one_lt.le
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
            exact ⟨hp.1.1, hp.1.2⟩
  -- Bound `P_hi`: each prime contributes `≤ 2n`, and `P_hi = (Ioc n (2*n)).filter Prime`
  have hP_hi_eq : P_hi = (Finset.Ioc n (2 * n)).filter Nat.Prime := by
    ext p; simp only [P_hi, P_all, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨hlt, hp⟩, hgt⟩ => ⟨⟨hgt, by omega⟩, hp⟩, fun ⟨⟨hgt, hle⟩, hp⟩ => ⟨⟨by omega, hp⟩, hgt⟩⟩
  have hhi : ∏ p ∈ P_hi, f p ≤ (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
    rw [hP_hi_eq]
    calc ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, f p
        ≤ ∏ _p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (2 * n) :=
          Finset.prod_le_prod fun p _ =>
            Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
      _ = (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := Finset.prod_const _
  rw [hcb, ← hfilt, hpart, Finset.prod_union hd2, Finset.prod_union hd1, hmid, mul_one]
  exact Nat.mul_le_mul hlo hhi

/-- Elementary inequality `Real.log x ≤ 4 * x ^ (1/4 : ℝ)` (in fact `log t ≤ t - 1` applied to `t = x^(1/4)`). -/
lemma log_le_four_mul_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

/-- Quantitative Chebyshev dyadic lower bound: for all `n ≥ 4096`, the number of primes in
`(n, 2n]` is at least `n / (10 * log n)`. -/
theorem pi_dyadic_lower_bound {n : ℕ} (hn : 4096 ≤ n) :
    (n : ℝ) / (10 * Real.log (n : ℝ)) ≤ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by norm_cast; omega)
  have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by norm_cast; omega)
  -- `4 ^ n < n * centralBinom n ≤ n * (2n)^sqrt(2n) * 4^(2n/3) * (2n)^pi`
  have h1 : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have h2 := centralBinom_le_prod_dyadic_primes (n := n) (by omega)
  have hnat : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) :=
    lt_of_lt_of_le h1 (Nat.mul_le_mul_left n h2)
  have hreal : (4 : ℝ) ^ n < (n : ℝ) * ((2 * (n : ℝ)) ^ (Nat.sqrt (2 * n)) *
      (4 : ℝ) ^ (2 * n / 3) *
      (2 * (n : ℝ)) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) := by
    exact_mod_cast hnat
  -- Take `Real.log` of both sides
  have hlog_lt := Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow, Real.log_mul hn_pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog_lt
  -- Bound `2*n/3 ≤ (2/3) * n` and `Nat.sqrt (2 * n) ≤ √(2 * n)`
  have hdiv3 : ((2 * n / 3 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
    have : 3 * (2 * n / 3) ≤ 2 * n := Nat.mul_div_le (2 * n) 3
    have h' : (3 : ℝ) * ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast this
    linarith
  have hsqrt_le : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    have : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
    have h' : (Nat.sqrt (2 * n) : ℝ) * (Nat.sqrt (2 * n) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast this
    nlinarith
  have hlog4_ge : (1.38 : ℝ) ≤ Real.log 4 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; push_cast
    have := Real.log_two_gt_d9
    linarith
  have hlog2_le : Real.log 2 ≤ 0.7 := by
    have := Real.log_two_lt_d9
    linarith
  -- Show `log n + √(2n) * log(2n) ≤ 0.25 * n` for `n ≥ 4096`
  -- Note `2n ≥ 8192`, `log(2n) ≤ 4 * (2n)^(1/4)`, so `√(2n) * log(2n) ≤ 4 * (2n)^(3/4)`
  -- and `(2n)^(1/4) ≥ 8192^(1/4) > 9`, Wait: `4 / 9 > 0.25`! Use `x^(1/6)`: `log t ≤ t - 1` on `t = (2n)^(1/6)` gives `log(2n) ≤ 6 * (2n)^(1/6)`!
  -- Even simpler: use `log x ≤ x / e`? Better: for `n ≥ 4096`, `2n ≥ 8192 = 2^13`.
  -- Actually `log(2n) = 8 * log((2n)^(1/8)) ≤ 8 * ((2n)^(1/8) - 1)`? Wait: `8 * (2n)^(-3/8)` for `2n = 8192`: `8192^(3/8) = 2^(39/8) ≈ 29.3`, `8/29.3 ≈ 0.27`.
  -- Better: use `t = (2n)^(1/4) / 2`! Wait: `Real.log (2n) = 4 * log ((2n)^(1/4))`, and `log u = log 4 + log (u / 4) ≤ log 4 + u / 4 - 1`!
  -- Let's check for `u = (2n)^(1/4) ≥ 8192^(1/4) > 9.5`:
  -- `log(2n) = 2 * log (√(2n))`, and `log y ≤ log 64 + y / 64 - 1` for `y = √(2n) ≥ 90`:
  -- `√(2n) * log(2n) ≤ √(2n) * (2 * (6 * 0.7) + 2 * √(2n) / 64 - 2) = √(2n) * 6.4 + (2n) / 32`!
  -- Since `√(2n) ≤ (2n) / 90`, `6.4 * √(2n) + (2n) / 32 ≤ (2n) * (6.4 / 90 + 1 / 32) = 2n * 0.1024 = 0.205 * n`!!
  -- OH!! GENIUS!! LINEAR TANGENT AT `y = 64` NEEDS ZERO `rpow`!!
  have hsq2n_ge : (90 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsq2n_pos : 0 < Real.sqrt (2 * (n : ℝ)) := by linarith
  have hlog_sq : Real.log (Real.sqrt (2 * (n : ℝ))) ≤ 6 * Real.log 2 + Real.sqrt (2 * (n : ℝ)) / 64 - 1 := by
    have h64 : (64 : ℝ) = 2 ^ (6 : ℕ) := by norm_num
    have hdiv : Real.log (Real.sqrt (2 * (n : ℝ)) / 64) ≤ Real.sqrt (2 * (n : ℝ)) / 64 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hsq2n_pos.ne' (by norm_num), h64, Real.log_pow] at hdiv
    push_cast at hdiv
    linarith
  have hlog2n_le : Real.log (2 * (n : ℝ)) ≤ 2 * (6 * 0.7 + Real.sqrt (2 * (n : ℝ)) / 64 - 1) := by
    have hsq_eq : Real.log (2 * (n : ℝ)) = 2 * Real.log (Real.sqrt (2 * (n : ℝ))) := by
      rw [Real.log_sqrt (by positivity)]; ring
    linarith
  have hlog2n_le_sq : Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) ≤ (0.21 : ℝ) * (n : ℝ) := by
    have hmul : Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) ≤
        Real.sqrt (2 * (n : ℝ)) * (2 * (6 * 0.7 + Real.sqrt (2 * (n : ℝ)) / 64 - 1)) :=
      mul_le_mul_of_nonneg_left hlog2n_le hsq2n_pos.le
    have hsq2 : Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) = 2 * (n : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hsq_lin : (90 : ℝ) * Real.sqrt (2 * (n : ℝ)) ≤ 2 * (n : ℝ) := by
      calc (90 : ℝ) * Real.sqrt (2 * (n : ℝ))
          ≤ Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hsq2n_ge hsq2n_pos.le
        _ = 2 * (n : ℝ) := hsq2
    nlinarith
  have hlogn_le : Real.log (n : ℝ) ≤ (0.01 : ℝ) * (n : ℝ) := by
    have h200 : Real.log ((n : ℝ) / 1000) ≤ (n : ℝ) / 1000 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h1000 : Real.log 1000 ≤ 10 * Real.log 2 := by
      have : (1000 : ℝ) ≤ 2 ^ (10 : ℕ) := by norm_num
      calc Real.log 1000 ≤ Real.log ((2 : ℝ) ^ (10 : ℕ)) := Real.log_le_log (by norm_num) this
        _ = 10 * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    rw [Real.log_div hn_pos.ne' (by norm_num)] at h200
    have hn4 : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  -- Combine into lower bound on `pi * log(2n)`
  have hpi_mul : (0.24 : ℝ) * (n : ℝ) ≤
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log (2 * (n : ℝ)) := by
    have h4_bound : ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 / 3 : ℝ) * (n : ℝ) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hdiv3 (by linarith)
    have hsq_bound : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤
        Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hsqrt_le hlog2n_pos.le
    have hthird : (0.46 : ℝ) * (n : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ) * Real.log 4 := by nlinarith
    linarith
  -- Compare `log(2n)` to `2 * log n` (since `n ≥ 4096 > 2`)
  have hlog2n_le2 : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hn_pos.ne']
    have : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by norm_cast; omega)
    linarith
  rw [div_le_iff₀ (by positivity)]
  have hpi_nn : (0 : ℝ) ≤ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := Nat.cast_nonneg _
  have h10 : (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log (2 * (n : ℝ)) ≤
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * (2 * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog2n_le2 hpi_nn
  linarith

/-- Lower bound on prime reciprocals in a dyadic interval `(n, 2n]` for `n ≥ 4096`. -/
lemma sum_recip_primes_Ioc_ge {n : ℕ} (hn : 4096 ≤ n) :
    1 / (20 * Real.log (n : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by norm_cast; omega)
  have hcard := pi_dyadic_lower_bound hn
  have hterm : ∀ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime,
      (1 : ℝ) / (2 * (n : ℝ)) ≤ (1 : ℝ) / (p : ℝ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
    exact one_div_le_one_div_of_le hp_pos (by exact_mod_cast hp.1.2)
  calc (1 : ℝ) / (20 * Real.log (n : ℝ))
      = ((n : ℝ) / (10 * Real.log (n : ℝ))) * (1 / (2 * (n : ℝ))) := by field_simp; ring
    _ ≤ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * (1 / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (1 : ℝ) / (2 * (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum hterm

/-! ### Divisibility of factorials by smooth numbers -/

/-- Every `N`-smooth positive integer `b ≤ 2 ^ (N ^ 2)` divides `(N ^ 4)!` (for `N ≥ 2`). -/
lemma smooth_dvd_factorial {N b M : ℕ} (hb_pos : 0 < b)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ b → p ≤ N)
    (hble : b ≤ 2 ^ M) (hM : M ≤ N ^ 3) :
    b ∣ (N ^ 4).factorial := by
  rw [← Nat.factorization_le_iff_dvd hb_pos.ne' (Nat.factorial_ne_zero _)]
  intro p
  by_cases hp : p.Prime
  · by_cases hpb : p ∣ b
    · have hpN : p ≤ N := hsmooth p hp hpb
      -- `2 ^ (b.factorization p) ≤ p ^ (b.factorization p) ≤ b ≤ 2 ^ M`, so `b.factorization p ≤ M`
      have hpow_dvd : p ^ (b.factorization p) ∣ b := Nat.ordProj_dvd b p
      have hpow_le : p ^ (b.factorization p) ≤ b := Nat.le_of_dvd hb_pos hpow_dvd
      have h2_le : 2 ^ (b.factorization p) ≤ 2 ^ M :=
        le_trans (Nat.pow_le_pow_left hp.two_le _) (le_trans hpow_le hble)
      have hv_le : b.factorization p ≤ M :=
        (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2_le
      -- Direct divisibility: `p ^ (N^4 / p) ∣ ∏ k ∈ Icc 1 (N^4 / p), (k * p) ∣ (N^4)!`
      have hfac_ge : N ^ 4 / p ≤ (N ^ 4).factorial.factorization p := by
        have hpow_dvd_fac : p ^ (N ^ 4 / p) ∣ (N ^ 4).factorial := by
          have hsub : (Finset.Icc 1 (N ^ 4 / p)).image (fun k => k * p) ⊆ Finset.Icc 1 (N ^ 4) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
            rw [Finset.mem_Icc] at hk ⊢
            refine ⟨Nat.mul_pos hk.1 hp.pos, ?_⟩
            exact le_trans (Nat.mul_le_mul_right p hk.2) (Nat.div_mul_le_self (N ^ 4) p)
          have hprod_dvd : (∏ x ∈ (Finset.Icc 1 (N ^ 4 / p)).image (fun k => k * p), x) ∣
              (∏ x ∈ Finset.Icc 1 (N ^ 4), x) := Finset.prod_dvd_prod_of_subset _ _ id hsub
          have hfac_eq : ∏ x ∈ Finset.Icc 1 (N ^ 4), x = (N ^ 4).factorial := by
            clear hsub hprod_dvd
            induction (N ^ 4) with
            | zero => simp
            | succ m ihm =>
              rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
              rw [Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), ihm, Nat.factorial_succ]
          rw [hfac_eq, Finset.prod_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp.pos hab),
              Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] at hprod_dvd
          exact dvd_trans (dvd_mul_left _ _) hprod_dvd
        exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hpow_dvd_fac
      have hN3_le : N ^ 3 ≤ N ^ 4 / p := by
        rw [Nat.le_div_iff_mul_le hp.pos]
        calc N ^ 3 * p ≤ N ^ 3 * N := Nat.mul_le_mul_left _ hpN
          _ = N ^ 4 := by ring
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpb]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime b hp]; exact Nat.zero_le _

/-! ### Harmonic sum lower bound in an arithmetic progression `≡ 1 (mod d)` -/

/-- Harmonic sum of integers `1 ≤ m ≤ M` with `gcd(m, Q) = 1` grows arbitrarily large. -/
lemma harmonic_coprime_unbounded (Q : ℕ) (hQ : 0 < Q) (B : ℝ) :
    ∃ M : ℕ, B ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m Q), (1 : ℝ) / (m : ℝ) := by
  -- Every `m = 1 + k * Q` (`0 ≤ k < K`) is coprime to `Q` and satisfies `1 / (1 + k * Q) ≥ 1 / ((k + 1) * Q)`
  -- Use `∑_{k=0}^{2^r - 1} 1 / (k + 1) ≥ 1 + r / 2`!
  have hharm : ∀ r : ℕ, (1 : ℝ) + (r : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ r), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_two, Finset.sum_range_add]
      have htail : (1 : ℝ) / 2 ≤ ∑ x ∈ Finset.range (2 ^ r), (1 : ℝ) / ((2 ^ r + x + 1 : ℕ) : ℝ) := by
        have hterm : ∀ x ∈ Finset.range (2 ^ r),
            (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / ((2 ^ r + x + 1 : ℕ) : ℝ) := by
          intro x hx
          rw [Finset.mem_range] at hx
          apply one_div_le_one_div_of_le (by positivity)
          have : 2 ^ r + x + 1 ≤ 2 ^ (r + 1) := by rw [pow_succ]; omega
          exact_mod_cast this
        calc (1 : ℝ) / 2
            = ((2 ^ r : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) := by
              rw [pow_succ]; push_cast; field_simp
          _ = ∑ _x ∈ Finset.range (2 ^ r), (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ x ∈ Finset.range (2 ^ r), (1 : ℝ) / ((2 ^ r + x + 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum hterm
      have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * max B 0 * (Q : ℝ))
  refine ⟨1 + (2 ^ r) * Q, ?_⟩
  let f : ℕ → ℕ := fun k => 1 + k * Q
  have hinj : Function.Injective f := fun x y h => by
    dsimp only [f] at h
    have : x * Q = y * Q := by omega
    exact Nat.eq_of_mul_eq_mul_right hQ this
  have hsub : (Finset.range (2 ^ r)).image f ⊆ (Finset.Icc 1 (1 + 2 ^ r * Q)).filter (fun m => Nat.Coprime m Q) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by dsimp only [f]; omega, by dsimp only [f]; exact Nat.add_le_add_left (Nat.mul_le_mul_right Q hk.le) 1⟩, ?_⟩
    dsimp only [f]
    refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
    have hdvd1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub h1 (dvd_mul_of_dvd_right h2 k)
      simpa [Nat.add_sub_cancel] using hsub
    exact hp.not_dvd_one hdvd1
  have hle1 : ∑ m ∈ (Finset.range (2 ^ r)).image f, (1 : ℝ) / (m : ℝ) ≤
      ∑ m ∈ (Finset.Icc 1 (1 + 2 ^ r * Q)).filter (fun m => Nat.Coprime m Q), (1 : ℝ) / (m : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  rw [Finset.sum_image (fun a _ b _ hab => hinj hab)] at hle1
  have hle2 : (1 / (Q : ℝ)) * ∑ k ∈ Finset.range (2 ^ r), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range (2 ^ r), (1 : ℝ) / (f k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hf_le : (f k : ℝ) ≤ (Q : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      dsimp only [f]
      have : 1 + k * Q ≤ Q * (k + 1) := by nlinarith
      exact_mod_cast this
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hf_pos : (0 : ℝ) < (f k : ℝ) := by dsimp only [f]; positivity
    calc (1 / (Q : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ))
        = 1 / ((Q : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 1 / (f k : ℝ) := one_div_le_one_div_of_le hf_pos hf_le
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have h3 : B ≤ (1 / (Q : ℝ)) * (1 + (r : ℝ) / 2) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hQ_pos]
    have hB : B ≤ max B 0 := le_max_left _ _
    have hBQ : B * (Q : ℝ) ≤ max B 0 * (Q : ℝ) := mul_le_mul_of_nonneg_right hB hQ_pos.le
    linarith
  have h4 := mul_le_mul_of_nonneg_left (hharm r) (by positivity : (0 : ℝ) ≤ 1 / (Q : ℝ))
  linarith

end JSP000264
