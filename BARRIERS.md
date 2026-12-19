# Formalization Scope and Barriers

## Formalized Claims

- **18 of 18 compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`:** formalizes in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only):
  - **Claim 0 prerequisites and Proposition L0:** class criterion (`class_criterion`), small exclusions `1, 2 ∉ E3(F)` (`not_inE3_one_two`), closure under positive multiples (`inE3_mul`), membership of every `n ≥ 3` with `p ∤ n` over an algebraically closed field (`inE3_of_not_dvd`, proved with rank-two difference/geometric families), comb family and cofinite threshold (`combMatrix_exotic_cube_zero`, `inE3_of_comb_ge`), characteristic-3 nilpotent `3 × 3` exclusion (`nilpotent_three_inClass_char_three`), size-4 existence in characteristic other than `2` when `-1` is a square (`inE3_four_of_exists_sq_neg_one`), and Proposition L0 parts (a)–(c) (`prop_L0`).
  - **Claim 3 (Theorem R):** explicit exotic cube-zero `p^k × p^k` Toeplitz matrix over `ZMod p` for every prime `p ≥ 5` and `k ≥ 2` (`theorem_R`), and all multiples `m * p^k ∈ E3(F)` over any field `F` of characteristic `p` (`inE3_prime_pow_mul`).
  - **Claims 1, 2 and 4 (Theorems P, S and Q(a)):** `p ∉ E3(F)` over every field of prime characteristic `p` (`not_inE3_prime`), `2p ∉ E3(F)` over every field of prime characteristic `p ≥ 3` (`not_inE3_two_mul_prime`), and `9 ∉ E3(F)` over every field of characteristic `3` (`not_inE3_nine_char_three`).
  - **Claim 5:** the exact spectrum over an algebraically closed field, `E3(F) = {n ≥ 3} \ {p, 2p}` for `p ≥ 5` (`e3_spectrum_ge_five`) and `E3(F) = {n ≥ 3} \ {3, 6, 9}` for `p = 3` (`e3_spectrum_char_three`), together with the existence halves (`e3_existence_ge_five`, `e3_existence_char_three`).

## External Hypotheses and Unformalized Claims

- **External hypotheses in `Challenge.lean`:** 0.
- **Unformalized claims among Claims 0–5:** 0. Secondary Claim 6 is outside this package (Scope Note 2).

## Scope Notes

1. **Strict separation from square-zero finding:** This package is a standalone track for the cube-zero exotic spectrum `E3(F)` (`T^3 = 0`, `T` outside the triangular and `θ`-circulant classes) and is strictly separate from `toeplitz-square-zero-nilpotent-counts`.
2. **Secondary Claim 6 excluded:** Secondary Claim 6 (`Theorem Q(b)`, `p^2 × p^2` structure theorem) is excluded from this package.
3. **Primary antecedents for `class_criterion` and reference access limits:** The scalar maximal Toeplitz algebras and matrix-product identity underlying `class_criterion` originate in Tamir Shalom (1987, *Linear Algebra Appl.* 96:211–226, `doi:10.1016/0024-3795(87)90345-4`; credited via full-text reading of Khan and Timotin 2019, `arXiv:1811.04252v2`, Section 2 and Lemma 3.1(i); paywalled full text of Shalom 1987 not read directly), with the general commutative-ring product criterion established by Kucerovsky, Mousavand, and Sarraf (2016, `doi:10.1080/23311835.2016.1154705`, Theorem 2.1). The 2020-02-25 corrected online PDF of Kucerovsky–Mousavand–Sarraf (2016) integrating the 2018 correction (`doi:10.1080/25742558.2018.1520444`, p. 11) was read in full, while the standalone 2018 publisher correction notice was not separately accessed; nothing in this package depends on the corrected DFT expressions.
