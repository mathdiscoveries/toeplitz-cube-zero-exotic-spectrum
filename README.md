# ToeplitzCubeZeroE3 (Lean 4.35.0 + Mathlib v4.35.0)

> **Disclosure:** Generated and mechanically checked by AI systems. No human mathematician has yet refereed the proof.

Standalone Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) formalization of the spectrum $E_3(F)$ of sizes of **exotic cube-zero Toeplitz matrices** over algebraically closed fields of odd prime characteristic $p \ge 3$: $E_3(F) = \{n \ge 3\} \setminus \{p, 2p\}$ for $p \ge 5$ and $E_3(F) = \{n \ge 3\} \setminus \{3, 6, 9\}$ for $p = 3$.

## Mathematical Setting

An $n \times n$ matrix $T$ over a field $F$ is **Toeplitz** (`IsToeplitz`) if $T_{i_1, j_1} = T_{i_2, j_2}$ whenever $i_1 + j_2 = i_2 + j_1$. It lies in one of the classical classes (`IsInClass`) if it is upper triangular, lower triangular, or $\theta$-circulant ($T_{i,j} = \theta T_{i', j'}$ whenever $i + j' + n = j + i'$); otherwise $T$ is **exotic** (`IsExoticToeplitz`). The spectrum $E_3(F)$ (`InE3 F n`) is the set of integers $n \ge 1$ admitting an exotic $n \times n$ Toeplitz matrix over $F$ with $T^3 = 0$.

**Compared Theorems (`18` of `18` in `Challenge.lean` / `Solution.lean` / `comparator.json`):**

1. `class_criterion` — for a Toeplitz matrix `T` of size `m + 1` over any field: `IsInClass T ↔ IsToeplitz (T * T) ↔ Matrix.rank (alphaBetaMatrix T) ≤ 1`.
2. `not_inE3_one_two` — `1, 2 ∉ E3(F)` over any field `F`.
3. `inE3_mul` — closure under multiples: `n ∈ E3(F) → k * n ∈ E3(F)` (`k ≥ 1`).
4. `inE3_of_not_dvd` — rank-two families: for algebraically closed `F` of odd prime char `p`, `n ≥ 3` and `p ∤ n` imply `n ∈ E3(F)`.
5. `combMatrix_exotic_cube_zero` — over any field of odd prime char `p`, the comb matrix `W(n, m)` is exotic with `W^3 = 0` whenever `n < p * m` and `2 * p * m ≤ 2 * n + m`.
6. `inE3_of_comb_ge` — cofinite threshold, over any field of odd prime char `p`: for `2 * p * p ≤ n + p`, `W(n, ⌊n / p⌋ + 1)` gives `n ∈ E3(F)`.
7. `nilpotent_three_inClass_char_three` — in char `3`, every nilpotent `3 × 3` Toeplitz matrix lies in a class (yielding `3 ∉ E3(F)` via `not_inE3_three_char_three` / `not_inE3_prime`).
8. `inE3_four_of_exists_sq_neg_one` — in char `≠ 2`, if `-1` is a square in `F`, then `4 ∈ E3(F)`.
9. `prop_L0` — Proposition L0 (a)–(c) for an algebraically closed field `F` of odd prime char `p ≥ 3`: (a) `n ∈ E3(F)` for every `n ≥ 3` with `p ∤ n` and every `n ≥ 1` with `p ∣ n` outside `{p, 2p, p^2}`, while `1, 2 ∉ E3(F)` (leaving at most `p`, `2p`, and `p^2` as candidate holes among `n ≥ 3`); (b) for `p ≥ 5`, `3, 4 ∈ E3(F)`; (c) for `p = 3`, `3 ∉ E3(F)` and `4, 5 ∈ E3(F)`.
10. `theorem_R` — explicit exotic cube-zero `p^k × p^k` Toeplitz matrix over `ZMod p` for prime `p ≥ 5` and `k ≥ 2`.
11. `inE3_prime_pow_mul` — `m * p ^ k ∈ E3(F)` over any field `F` of prime char `p ≥ 5` (`k ≥ 2`, `m ≥ 1`).
12. `e3_existence_ge_five` — for algebraically closed `F` of prime char `p ≥ 5`, every `n ≥ 3` outside `{p, 2p}` lies in `E3(F)`.
13. `e3_existence_char_three` — for algebraically closed `F` of char `3`, `1, 2, 3 ∉ E3(F)` and every `n ≥ 3` outside `{3, 6, 9}` lies in `E3(F)`.
14. `not_inE3_prime` — `p ∉ E3(F)` over any field `F` of prime char `p`.
15. `not_inE3_two_mul_prime` — `2 * p ∉ E3(F)` over any field `F` of prime char `p ≥ 3`.
16. `not_inE3_nine_char_three` — `9 ∉ E3(F)` over any field `F` of char `3`.
17. `e3_spectrum_ge_five` — for algebraically closed `F` of prime char `p ≥ 5`, `n ∈ E3(F) ↔ 3 ≤ n ∧ n ≠ p ∧ n ≠ 2 * p`.
18. `e3_spectrum_char_three` — for algebraically closed `F` of char `3`, `n ∈ E3(F) ↔ 3 ≤ n ∧ n ≠ 3 ∧ n ≠ 6 ∧ n ≠ 9`.

Out of scope: the `p^2 × p^2` structure theorem (secondary Claim 6, Theorem Q(b)) is not formalized here; see `BARRIERS.md`.

## Package Layout

- `Challenge.lean` — standalone specification (holds the 18 intentional comparator `sorry` placeholders).
- `Solution.lean` — re-exports `ToeplitzCubeZeroE3` matching `Challenge.lean` via `comparator.json`.
- `comparator.json` — Palomar comparator configuration (`18` compared theorems, `8` compared definitions, standard axioms `[propext, Classical.choice, Quot.sound]`).
- `ToeplitzCubeZeroE3.lean` — root library barrel.
- `ToeplitzCubeZeroE3/Defs.lean` — specification definitions verbatim as in `Challenge.lean`.
- `ToeplitzCubeZeroE3/Basic.lean` — class criterion, `1, 2 ∉ E3(F)`, blow-up multiples, `N3(b)`, `3 ∈ E3` (`char ≠ 2, 3`), and `C4(b)` existence.
- `ToeplitzCubeZeroE3/Families.lean` — rank-two difference/geometric families (`Theorem F(c)`) and comb matrices (`Theorem G`).
- `ToeplitzCubeZeroE3/TheoremR.lean` — `Theorem R` explicit `p^k × p^k` matrix over `ZMod p` and field pushforward.
- `ToeplitzCubeZeroE3/Apolar.lean` — apolarity for a linear functional on polynomials: degree-bounded Bezout, rank bounds from cube zero, the annihilator generator, Wronskian constraints, and the dichotomy (`core_dichotomy`) for cube-zero functionals at positive sizes `n ≥ 1` satisfying `(n : F) = 0`, `SplitsInPowers F n`, and `WronskianRigid F n`.
- `ToeplitzCubeZeroE3/NoGo.lean` — translation from Toeplitz matrices to functionals, descent from the algebraic closure, and the exclusions of `p`, `2p` and `9`.
- `ToeplitzCubeZeroE3/Assembly.lean` — `prop_L0`, `e3_existence_ge_five`, `e3_existence_char_three`, `e3_spectrum_ge_five`, `e3_spectrum_char_three`.
- `ToeplitzCubeZeroE3/Sanity.lean` — 16 affirmative/negative definition unit tests and 18 hypothesis-satisfiability witnesses.
- `ToeplitzCubeZeroE3/Verify.lean` — `#print axioms` queries for all 107 explicitly listed library theorems and lemmas in `Defs`, `Basic`, `Families`, `TheoremR`, `Apolar`, `NoGo` and `Assembly` (the `Sanity.lean` unit tests are not queried).
- `ToeplitzCubeZeroE3/receipt.json`, `ToeplitzCubeZeroE3/axioms.out` — record of the kernel build and its `#print axioms` output.
- `ToeplitzCubeZeroE3/fidelity.json`, `ToeplitzCubeZeroE3/fidelity-packet-record.json` — record of the automated statement-fidelity assessment by AI systems (18 compared theorem mappings, scope count of 8 specification definitions, witness links, and three arithmetic-operator signoffs) and digest record for the accompanying exported declaration packet (8 Lean specification definitions and 18 theorem statements).
- `BARRIERS.md`, `formalization.yaml`, `CITATION.cff`, `.zenodo.json`, `LICENSE`, `.github/workflows/palomar-preflight.yml`.

## Building

```bash
lake build ToeplitzCubeZeroE3 Challenge Solution ToeplitzCubeZeroE3.Sanity
lake env lean ToeplitzCubeZeroE3/Verify.lean
```

## Prior Work and Antecedents

- **Tamir Shalom** (1987), *"On algebras of Toeplitz matrices"*, *Linear Algebra Appl.* 96:211–226 (`https://doi.org/10.1016/0024-3795(87)90345-4`) — Primary antecedent for the scalar maximal Toeplitz algebras and the Toeplitz product identity underlying `class_criterion`; credited via full-text reading of Khan and Timotin (2019, Section 2 and Lemma 3.1(i)); paywalled full text not read directly.
- **Dan Kucerovsky, Kaveh Mousavand, and Aydin Sarraf** (2016), *"On some properties of Toeplitz matrices"*, *Cogent Mathematics* 3:1154705 (`https://doi.org/10.1080/23311835.2016.1154705`; 2020-02-25 corrected online version incorporating the 2018 *Correction*, *Cogent Math. Stat.* 5:1520444, `https://doi.org/10.1080/25742558.2018.1520444`, read in full; standalone publisher notice not separately accessed) — Establishes the general commutative-ring Toeplitz product criterion (Theorem 2.1) and counts degree-two nilpotent (`T^2 = 0`) and involutory Toeplitz matrices over prime fields.
- **Kent Griffin, Jeffrey L. Stuart, and Michael J. Tsatsomeros** (2008), *"Noncirculant Toeplitz matrices all of whose powers are Toeplitz"*, *Czechoslovak Math. J.* 58(133):1185–1193 (`https://doi.org/10.1007/s10587-008-0078-8`) — Studies Toeplitz matrices all of whose powers are Toeplitz over `ℂ` (whereas exotic cube-zero Toeplitz matrices have non-Toeplitz square).
- **Muhammad Ahsan Khan and Dan Timotin** (2019), *"Algebras of block Toeplitz matrices with commuting entries"*, `arXiv:1811.04252v2` — Summarizes the scalar maximal Toeplitz algebras and Shalom's product criterion (Section 2 and Lemma 3.1(i)) in the course of classifying block Toeplitz algebras.
- **Richard A. Brualdi and Keith L. Chavey** (1993), *"Linear spaces of Toeplitz and nilpotent matrices"*, *J. Combin. Theory Ser. A* 63:65–78 (`Zbl 0772.05019`) — Dimension bounds for linear spaces of Toeplitz and nilpotent matrices.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
