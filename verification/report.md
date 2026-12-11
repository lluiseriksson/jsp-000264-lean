# Lean Verification Report: JSP-000264 (Erdős Problem #318)

## Conclusion

> **Overall verdict: Verification passed.**
>
> For JSP-000264 (Erdős Problem #318, resolved mathematically by P. Erdős and E. G. Straus (1975), R. Sattler (1975, 1982), and Daniel Larsen (2026), *Sufficiently abundant numbers are pseudoperfect*, Theorems 4 and 6, pp. 5 to 9), this submission at proof repository commit SHA `4e9ca499a3b4087431e40f09b0cb88df308d0ea7` fully solves the original problem. Decisive reason: an unmodified clean build from source of all eight project modules (7,479 lines of Lean 4) succeeded with exit code 0 and zero warnings in an isolated checkout (225 s); the official `lean-verify` automation (`audit.py preflight` and `audit.py run`) returned `mechanical_status: standard_axioms_only` and `inputs_stable: true` with exit code 0 across all seven target declarations (`JSP000264.erdos_318_infinite_AP`, `JSP000264.erdos_318_parts_i`, `JSP000264.erdos_318_parts_ii`, `JSP000264.erdos_318_contain_single_even`, `JSP000264.erdos_318_univ`, `JSP000264.erdos_318_odd`, and `JSP000264.erdos_318_squares`), depending exclusively on `[propext, Classical.choice, Quot.sound]`; and semantic statement review confirms complete coverage of every part of Erdős Problem #318 without extra hypotheses.

| Required question | Explicit judgment | Decisive evidence |
| --- | --- | --- |
| Does the proof address the specified original problem? | Yes | `JSP000264.P₁`, `JSP000264.partialDensity`, `JSP000264.HasDensity`, `JSP000264.HasPosDensity`, `JSP000264.IsAPOfLengthWith`, `JSP000264.IsAPOfLength`, and all seven target theorems match Erdős Problem #318 and the canonical `FormalConjectures/ErdosProblems/318.lean` formulation verbatim. |
| Did the specified commit actually pass verification? | Yes | Clean unmodified `lake build` on commit `4e9ca499a3b4087431e40f09b0cb88df308d0ea7` completed 8,932 jobs in 225 s with exit code 0 and zero warnings; `audit.py preflight` and `audit.py run` both exited 0 (`standard_axioms_only`, `inputs_stable: true`). |
| Does it fully solve the original problem? | Yes | Proves every part of Erdős Problem #318: property `P₁` for all infinite arithmetic progressions (`erdos_318_infinite_AP`), the positive natural density counterexample (`erdos_318_parts_i`), Larsen's 2026 theorem that the set of perfect squares greater than 1 has property `P₁` (`erdos_318_parts_ii`), the single even integer obstruction (`erdos_318_contain_single_even`), `P₁` for `Set.univ` and odd integers (`erdos_318_univ`, `erdos_318_odd`), and the failure of `P₁` on all squares including 1 (`erdos_318_squares`), with zero `sorry`, zero `admit`, and zero `native_decide`. |
| Does it meet the Lean completeness requirements for this verification? | Meets | Satisfies all criteria of `TheJustinSunPrize/awards` `skills/lean-verify/SKILL.md`: pinned toolchain `leanprover/lean4:v4.34.1`, pinned `lake-manifest.json`, zero placeholder tactics, zero nonstandard axioms, and clean isolated rebuild from source. |

This conclusion concerns Lean proof verification under the `lean-verify` acceptance criteria, not PR merging, awards, or payments.

## Pinned Evidence

| Field | Value |
| --- | --- |
| Verification window (UTC) | `2026-12-11T08:27:46Z` to `2026-12-11T08:45:06Z` |
| Problem identifier | `JSP-000264` (`problems/catalog-0201-0300.md#JSP-000264`, Erdős Problem #318) |
| Problem source | `https://www.erdosproblems.com/318` |
| Original publications | Daniel Larsen (2026), *Sufficiently abundant numbers are pseudoperfect*, preprint (Theorems 4 and 6, pp. 5 to 9); R. Sattler (1982), *On a problem of Erdős and Graham*, *Nieuw Arch. Wiskd.* (3) 30, pp. 183 to 192; P. Erdős and E. G. Straus (1975); R. Sattler (1975) |
| Lean repository | `https://github.com/lluiseriksson/jsp-000264-lean` |
| Claimed branch | `main` |
| Checked proof commit (Commit A) | `4e9ca499a3b4087431e40f09b0cb88df308d0ea7` |
| Report commit (Commit B) | Parent is `4e9ca499a3b4087431e40f09b0cb88df308d0ea7`; adds `verification/` artifacts only without modifying any Lean source or Lake configuration |
| Target declarations | `JSP000264.erdos_318_infinite_AP` (`JSP000264/InfiniteAP.lean`), `JSP000264.erdos_318_parts_i` (`JSP000264/Defs.lean`), `JSP000264.erdos_318_parts_ii` (`JSP000264/Squares.lean`), `JSP000264.erdos_318_contain_single_even` (`JSP000264/Defs.lean`), `JSP000264.erdos_318_univ` (`JSP000264/InfiniteAP.lean`), `JSP000264.erdos_318_odd` (`JSP000264/InfiniteAP.lean`), `JSP000264.erdos_318_squares` (`JSP000264/Defs.lean`) |
| `JSP000264.lean` SHA-256 | `b8b38bbfc81c57b9cf7455738696c105ae714f5acad92e8b31384db3668c02ab` |
| `JSP000264/Defs.lean` SHA-256 | `dd6acf6df96eb8c0a7aa9fddcc723a228ac667d558d46b1f716a4f985f7aa5bc` |
| `JSP000264/Chebyshev.lean` SHA-256 | `3cdb909a9e54dc853beebf09c451b81e2af9d3491aee9669c054cfc31a13a5ff` |
| `JSP000264/CircleKernel.lean` SHA-256 | `a09d47a76bb29d835e6f6ca3e108e77ee923e9533889583dc8bc1cbd594863d5` |
| `JSP000264/CircleMethod.lean` SHA-256 | `9fb6b2bcc76175a167574fd0d1f0a12e200520d16eb43ac266b8da1f5929e600` |
| `JSP000264/CircleThreshold.lean` SHA-256 | `a9d3d9cdb834131e85e28bcea6e7bdd717a38e28e44b03eda1e18e2f6baef521` |
| `JSP000264/Squares.lean` SHA-256 | `a4820e43e3c7a379091b38e43de80093e10b492226512a8fa7030996bc4e99f5` |
| `JSP000264/InfiniteAP.lean` SHA-256 | `a73a6f5b7b3cb6ac221fd834b15855bd2e8bddb32686fd927c4d635fd3af5637` |
| `lean-toolchain` SHA-256 | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `lakefile.toml` SHA-256 | `cb978ae2bca96678588747acb1bf6785608c79e2117e519a990d7297df322b76` |
| `lake-manifest.json` SHA-256 | `088c11f204b434bd53541ce34f162849449f42cef6976eb002cac8c7c60df8fa` |
| `targets.json` SHA-256 | `2bffdabe1db94540151cfdc42f878b6c93b48419f2133287bcb5eedd3a28a54a` |
| `audit.py` SHA-256 | `5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07` |

## Mathematical Statement and Coverage

### Exact Original Problem

Let $A \subseteq \mathbb{N}$ be a set of natural numbers. Say that $A$ has property $P_1$ if for every nonconstant function $f : A \setminus \{0\} \to \{-1, 1\}$ there exists a nonempty finite subset $S \subseteq A \setminus \{0\}$ such that
$$\sum_{n \in S} \frac{f(n)}{n} = 0.$$
Erdős and Graham (1980, p. 42) asked: (1) whether every infinite arithmetic progression $A$ has property $P_1$ (answered affirmatively by Sattler 1982, extending Erdős and Straus 1975 and Sattler 1975 for $\mathbb{N}$ and the odd integers); (2) whether there exists a set $A \subseteq \mathbb{N}$ of positive natural density failing $P_1$ (answered affirmatively by inserting a single positive even integer into the odd integers, giving density $1/2$); and (3) whether the set of perfect squares greater than $1$, $\{n^2 : n \ge 2\}$, has property $P_1$ (whereas all squares including $1$ fail $P_1$ since $\sum_{n \ge 2} 1/n^2 < 1$). Daniel Larsen (2026, Theorems 4 and 6, pp. 5 to 9) resolved part (3) affirmatively via a weighted Fourier circle method and greedy peeling recursion.

### Formalized Definitions and Main Theorems

In `JSP000264/Defs.lean`:

```lean
def P₁ (A : Set ℕ) : Prop := ∀ (f : ℕ → ℝ),
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) →
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1) →
  Set.range f ⊆ {1, -1} →
  ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ A \ {0} ∧ ∑ n ∈ S, f n / n = 0

noncomputable abbrev partialDensity (S : Set ℕ) (A : Set ℕ := Set.univ) (b : ℕ) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

def HasDensity (S : Set ℕ) (α : ℝ) (A : Set ℕ := Set.univ) : Prop :=
  Tendsto (fun b : ℕ => partialDensity S A b) atTop (𝓝 α)

def HasPosDensity (S : Set ℕ) (A : Set ℕ := Set.univ) : Prop :=
  ∃ α > 0, HasDensity S α A

def IsAPOfLengthWith (s : Set ℕ) (l : ℕ∞) (a d : ℕ) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def IsAPOfLength (s : Set ℕ) (l : ℕ∞) : Prop :=
  ∃ a d, IsAPOfLengthWith s l a d

theorem erdos_318_contain_single_even {A : Set ℕ} (hA : A.Infinite)
    (heven : {n | n ∈ A \ {0} ∧ Even n}.ncard = 1) : ¬ P₁ A

theorem erdos_318_parts_i : ∃ A : Set ℕ, HasPosDensity A ∧ ¬ P₁ A

theorem erdos_318_squares : ¬ P₁ {n : ℕ | IsSquare n}
```

In `JSP000264/Squares.lean`:

```lean
theorem erdos_318_parts_ii : P₁ ({n : ℕ | IsSquare n} \ {1})
```

In `JSP000264/InfiniteAP.lean`:

```lean
theorem erdos_318_infinite_AP {A : Set ℕ} (hA : IsAPOfLength A ⊤) : P₁ A

theorem erdos_318_univ : P₁ Set.univ

theorem erdos_318_odd : P₁ {n : ℕ | Odd n}
```

### Coverage Matrix

| Requirement | Scope and edge cases | Target theorem(s) | Coverage | Notes |
| --- | --- | --- | --- | --- |
| Property `P₁` for every infinite AP | Arbitrary first term `a` (including `a = 0` and `gcd(a, d) > 1`) and common difference `d > 0`, reduced via `P₁_of_scale` and Euler's theorem to `e = 2 * φ(d)` circle method with elementary zero-Dirichlet `B_tail` | `JSP000264.erdos_318_infinite_AP` | Full | Proved in `JSP000264/InfiniteAP.lean` |
| Positive natural density counterexample | `A = insert 2 {n | Odd n}` proved to have exact natural density `1/2 > 0` and to fail `P₁` | `JSP000264.erdos_318_parts_i` | Full | Proved in `JSP000264/Defs.lean` |
| Property `P₁` for perfect squares greater than 1 | Full formalization of Larsen (2026) Theorems 4 and 6 via smooth-rough factorization, peeling recursion, and four-range Fourier circle method | `JSP000264.erdos_318_parts_ii` | Full | Proved in `JSP000264/Squares.lean` |
| Single positive even integer obstruction | Any infinite `A ⊆ ℕ` with `|{n ∈ A \ {0} : Even n}| = 1` fails `P₁` via 2-adic valuation parity | `JSP000264.erdos_318_contain_single_even` | Full | Proved in `JSP000264/Defs.lean` |
| Corollaries for `Set.univ` and odd integers | Direct specialization of `erdos_318_infinite_AP` to `(a, d) = (0, 1)` and `(1, 2)` | `JSP000264.erdos_318_univ`, `JSP000264.erdos_318_odd` | Full | Proved in `JSP000264/InfiniteAP.lean` |
| Failure of `P₁` on all squares including 1 | Telescoping upper bound `∑_{k ≥ 2} 1/k^2 ≤ 3/4 < 1` forces `1` to be unbalanceable | `JSP000264.erdos_318_squares` | Full | Proved in `JSP000264/Defs.lean` |

## Environment and Execution

| Item | Observed value and evidence |
| --- | --- |
| OS, architecture, isolation | Ubuntu 24.04 LTS, `Linux ns3207729 6.8.0-151-generic #151-Ubuntu SMP PREEMPT_DYNAMIC x86_64`, executed inside isolated `systemd-run` cgroup scope (`--mem 16G --cpus 4 --timeout 1800`) on a fresh `git clone` checked out at `4e9ca499a3b4087431e40f09b0cb88df308d0ea7` |
| Toolchain | `lean-toolchain`: `leanprover/lean4:v4.34.1`; Lake: `Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)`; Lean: `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)` from trusted path `/srv/cache/elan/toolchains/leanprover--lean4---v4.34.1/bin/lake` |
| Dependencies | `lake-manifest.json` (SHA-256 `088c11f204b434bd53541ce34f162849449f42cef6976eb002cac8c7c60df8fa`), pinning `mathlib` `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`); only `.lake/packages` was reused while all 8 project modules of `JSP000264` were compiled cleanly from source |
| Unmodified clean build | `/srv/cache/elan/toolchains/leanprover--lean4---v4.34.1/bin/lake build` in isolated checkout: exit code `0`, `8932` jobs, elapsed `225 s` (`Defs` 12 s, `CircleKernel` 34 s, `Chebyshev` 35 s, `CircleMethod` 51 s, `CircleThreshold` 17 s, `Squares` 38 s, `InfiniteAP` 54 s, `JSP000264` 7.1 s), zero warnings |
| `audit.py preflight` | Exit code `0`, `ready_for_target_checks: true`, `issues: []`, clean `git_status: ""` |
| `audit.py run` | Exit code `0`, `mechanical_status: standard_axioms_only`, `inputs_stable: true`, all 21 subcommands exited `0` |

### Target Verification Summary (`audit.py run`)

| Target ID | Declaration | `lake build +<Module>` | `lake env lean <File>` | Audit file check | Status | Observed axioms |
| --- | --- | --- | --- | --- | --- | --- |
| `erdos_318_infinite_AP` | `JSP000264.erdos_318_infinite_AP` | exit 0 (11.73 s) | exit 0 (210.29 s, 0 bytes output) | exit 0 (27.24 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `erdos_318_parts_i` | `JSP000264.erdos_318_parts_i` | exit 0 (36.54 s) | exit 0 (32.15 s, 0 bytes output) | exit 0 (15.46 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `erdos_318_parts_ii` | `JSP000264.erdos_318_parts_ii` | exit 0 (16.07 s) | exit 0 (161.46 s, 0 bytes output) | exit 0 (16.21 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `erdos_318_contain_single_even` | `JSP000264.erdos_318_contain_single_even` | exit 0 (24.06 s) | exit 0 (33.07 s, 0 bytes output) | exit 0 (11.19 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `erdos_318_univ` | `JSP000264.erdos_318_univ` | exit 0 (10.15 s) | exit 0 (79.25 s, 0 bytes output) | exit 0 (7.63 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `erdos_318_odd` | `JSP000264.erdos_318_odd` | exit 0 (7.95 s) | exit 0 (51.77 s, 0 bytes output) | exit 0 (9.06 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `erdos_318_squares` | `JSP000264.erdos_318_squares` | exit 0 (10.57 s) | exit 0 (23.91 s, 0 bytes output) | exit 0 (13.48 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |

## Source Audit and Trust Boundary

* Full source scan across all 8 Lean files (`JSP000264.lean` and `JSP000264/*.lean`, 7,479 lines total) confirmed zero occurrences of `sorry`, `admit`, `native_decide`, `implemented_by`, or custom `axiom` declarations.
* All analytic, Fourier, and number theoretic arguments (quantitative Chebyshev dyadic prime lower bounds, finite Fourier orthogonality, Jordan's inequality, unconditional exponential decay across all four frequency ranges, uniform threshold dominance, greedy peeling recursion, smooth-rough square factorization, and elementary zero-Dirichlet smooth subset construction modulo `d`) are proved directly within Lean 4 and Mathlib without external decision procedures, native code execution, or `maxHeartbeats` overrides.
* Before and after file hashes recorded by `audit.py run` match identically (`inputs_stable: true`), and `git status` remained empty throughout verification.
* Supporting raw audit outputs (`targets.json`, `preflight_result.json`, `check_result.json`, and `clean_build.log`) are stored alongside this report in `verification/`.
