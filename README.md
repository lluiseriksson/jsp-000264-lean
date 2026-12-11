# JSP-000264: Erdos Problem #318 (Signed Unit Fractions on Infinite Arithmetic Progressions and Squares)

This repository provides a complete, independent Lean 4 (`v4.34.1` + Mathlib) formalization of **The Justin Sun Prize problem JSP-000264** (**Erdos Problem #318**), covering every part of the canonical statement in `FormalConjectures/ErdosProblems/318.lean`.

## Problem Statement

A set `A ⊆ ℕ` has property `P₁` if for every nonconstant function `f : A \ {0} → {-1, 1}` there exists a nonempty finite subset `S ⊆ A \ {0}` such that

```
∑ n ∈ S, f n / n = 0.
```

Equivalently, for every partition of `A \ {0}` into two nonempty parts `X` and `Y`, there exist nonempty finite subsets `X' ⊆ X` and `Y' ⊆ Y` having equal sums of reciprocals.

## Formalized Results

All seven theorems from `FormalConjectures/ErdosProblems/318.lean` are proved completely with zero `sorry`, zero `admit`, zero `native_decide`, zero warnings, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Declaration | Statement | Module |
| --- | --- | --- |
| `JSP000264.erdos_318_infinite_AP` | Every infinite arithmetic progression `A` satisfies `P₁ A` | `JSP000264/InfiniteAP.lean` |
| `JSP000264.erdos_318_parts_i` | There exists a set `A ⊆ ℕ` of positive natural density with `¬ P₁ A` | `JSP000264/Defs.lean` |
| `JSP000264.erdos_318_parts_ii` | The set of perfect squares greater than `1` satisfies `P₁ ({n | IsSquare n} \ {1})` | `JSP000264/Squares.lean` |
| `JSP000264.erdos_318_contain_single_even` | Any infinite set containing exactly one positive even integer fails `P₁` | `JSP000264/Defs.lean` |
| `JSP000264.erdos_318_univ` | `Set.univ` satisfies `P₁ Set.univ` | `JSP000264/InfiniteAP.lean` |
| `JSP000264.erdos_318_odd` | The odd natural numbers satisfy `P₁ {n | Odd n}` | `JSP000264/InfiniteAP.lean` |
| `JSP000264.erdos_318_squares` | The full set of squares `{n | IsSquare n}` fails `P₁` | `JSP000264/Defs.lean` |

## Mathematical References

1. **Daniel Larsen (2026)**, *Sufficiently abundant numbers are pseudoperfect*, preprint (arXiv / Erdos Problems #318 & #825), Theorems 4 and 6 (pp. 5 to 9): establishes the weighted Fourier circle method (Theorem 4) and proves `P₁` for the set of perfect squares greater than `1` (Theorem 6).
2. **R. Sattler (1982)**, *On a problem of Erdos and Graham*, Nieuw Arch. Wiskd. (3) 30, pp. 183 to 192; **P. Erdos and E. G. Straus (1975)**; **R. Sattler (1975)**: establish `P₁` for every infinite arithmetic progression, `Set.univ`, and the odd integers, together with the single even integer obstruction and positive density counterexample `insert 2 {n | Odd n}`.

## Proof Architecture

1. **`JSP000264/Defs.lean`**: Canonical definitions (`P₁`, `partialDensity`, `HasDensity`, `HasPosDensity`, `IsAPOfLengthWith`, `IsAPOfLength`, `w`, `wQ`), partition and scaling invariance lemmas, the 2-adic parity obstruction (`erdos_318_contain_single_even`), the density `1/2` counterexample (`erdos_318_parts_i`), and the telescoping bound `< 3/4` proving `erdos_318_squares`.
2. **`JSP000264/Chebyshev.lean`**: Quantitative Chebyshev dyadic prime lower bound (`pi_dyadic_lower_bound`: `n / (10 log n) ≤ π(2n) − π(n)` for `n ≥ 4096`), dyadic prime reciprocal lower bound (`sum_recip_primes_Ioc_ge`), factorial divisibility for smooth numbers (`smooth_dvd_factorial`), and unboundedness of coprime harmonic sums (`harmonic_coprime_unbounded`).
3. **`JSP000264/CircleKernel.lean`**: Additive character `eC`, symmetric frequency window `symIco`, finite Fourier orthogonality (`fourier_orth_symIco`), centered residues `centRem`, weighted character product `gAlpha` / `fTerm`, exact Fourier identity (`weightedSolCount_eq_re_sum`), Jordan's inequality, unconditional exponential modulus decay (`norm_fTerm_le_exp`), and branch-cut-free polar positivity (`fTerm_re_pos`).
4. **`JSP000264/CircleMethod.lean`**: Generalized Larsen (2026) Theorem 4 for arbitrary exponent `e ≥ 2` and dyadic prime power blocks `Q_i ⊆ [x_i^e, (2 x_i)^e)`, covering all four frequency ranges including the top-band `b₀ ∤ M` closure (`range4_top_norm_le`) and the exact two-subset rational corollary (`exists_two_subsets_of_solCount`).
5. **`JSP000264/CircleThreshold.lean`**: Elementary polynomial dominance via `v^k / k! ≤ exp(v)` yielding an explicit uniform threshold `X₀(e, ε_lo, α_hi)` independent of the number of dyadic scales `s` (`exists_x0_circleMethod`).
6. **`JSP000264/Squares.lean`**: Complete formalization of Larsen (2026) Theorem 6 (`erdos_318_parts_ii`) via smooth-rough factorization, finite telescoping tail bounds, the greedy peeling recursion (`peeling_recursion`), Hypothesis 3 verification, and `exists_x0_circleMethod`.
7. **`JSP000264/InfiniteAP.lean`**: Complete proof of `erdos_318_infinite_AP`, `erdos_318_univ`, and `erdos_318_odd` by combining the `e = 2 * Nat.totient d` specialization of `exists_x0_circleMethod`, an elementary zero-Dirichlet construction of `N`-smooth `B_tail ⊆ {v ≥ 1 : v ≡ 1 [MOD d]}` (`exists_B_tail_modEq_one`), and Euler's theorem multiplier reduction.

## Building and Verification

```bash
lake exe cache get
lake build
```

Full independent verification artifacts (`verification/report.md`, `verification/targets.json`, `verification/preflight_result.json`, `verification/check_result.json`, and `verification/clean_build.log`) are recorded in the `verification/` directory.

## License

MIT License (see `LICENSE`).
