/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Palomar Challenge: Exotic Cube-Zero Toeplitz Spectrum `E3(F)` in Odd Characteristic

Standalone Lean 4 specification (definitions verbatim as in `ToeplitzCubeZeroE3/Defs.lean`,
matched by `Solution.lean` via `comparator.json`) of the `E3(F)` spectrum theorem:
- Claim 0 prerequisites: class criterion (`IsInClass T ↔ IsToeplitz (T * T) ↔ rank [α; β] ≤ 1`),
  exclusions `1, 2 ∉ E3(F)`, closure under multiples `n ∈ E3(F) → k * n ∈ E3(F)`, rank-two
  families (`Theorem F(c)`), comb family (`Theorem G`), `n = 3` in char `3` (`Theorem N3(b)`),
  `n = 4` existence (`Theorem C4(b)`), and Proposition L0 (a)–(c).
- Claim 3 (`Theorem R`): explicit exotic cube-zero Toeplitz matrix at `n = p ^ k` (`p ≥ 5`,
  `k ≥ 2`) over `ZMod p`, and all multiples over any field of characteristic `p`.
- Claims 1, 2 and 4 (Theorems P, S and Q(a)): `p ∉ E3(F)`, `2p ∉ E3(F)` for `p ≥ 3`, and
  `9 ∉ E3(F)` for `p = 3`, over every field `F` of characteristic `p`.
- Claim 5: the exact spectrum over algebraically closed fields (`e3_spectrum_ge_five`,
  `e3_spectrum_char_three`), together with its existence half (`e3_existence_ge_five`,
  `e3_existence_char_three`).
-/

@[expose] public section

namespace ToeplitzCubeZeroE3

/-- An `n × n` matrix `T` is Toeplitz if entries depend only on the diagonal offset `i - j`. -/
def IsToeplitz {F : Type} {n : ℕ} (T : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : Fin n, i₁.1 + j₂.1 = i₂.1 + j₁.1 → T i₁ j₁ = T i₂ j₂

/-- A matrix `T` lies in one of the three classical Toeplitz classes: upper triangular (`α = 0`),
lower triangular (`β = 0`), or `θ`-circulant (`β = θ α` for some `θ ∈ F`). -/
def IsInClass {F : Type} [Field F] {n : ℕ} (T : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j : Fin n, j.1 < i.1 → T i j = 0) ∨
  (∀ i j : Fin n, i.1 < j.1 → T i j = 0) ∨
  (∃ θ : F, ∀ i j i' j' : Fin n, i.1 + j'.1 + n = j.1 + i'.1 → T i j = θ * T i' j')

/-- A Toeplitz matrix is *exotic* if it lies in none of the three classes. -/
def IsExoticToeplitz {F : Type} [Field F] {n : ℕ} (T : Matrix (Fin n) (Fin n) F) : Prop :=
  IsToeplitz T ∧ ¬ IsInClass T

/-- The cube-zero exotic Toeplitz spectrum `E3(F)`: positive integers `n` admitting an exotic
`n × n` Toeplitz matrix `T` over `F` with `T^3 = 0`. -/
def InE3 (F : Type) [Field F] (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ T : Matrix (Fin n) (Fin n) F, IsExoticToeplitz T ∧ T * T * T = 0

/-- The `2 × m` matrix `[α; β]` attached to an `(m + 1) × (m + 1)` matrix `T`, whose `k`-th column
(`d = k + 1`) holds `α_d = T(d, 0)` and `β_d = T(0, m + 1 - d)`. -/
def alphaBetaMatrix {F : Type} {m : ℕ} (T : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    Matrix (Fin 2) (Fin m) F :=
  fun r k => if r = 0 then T k.succ 0 else T 0 k.rev.succ

/-- The `0/1` comb Toeplitz matrix `W(n, m)` with `(i, j)` entry `1` iff `m ∣ i - j + n`. -/
def combMatrix (F : Type) [Field F] (n m : ℕ) : Matrix (Fin n) (Fin n) F :=
  fun i j => if Nat.ModEq m (i.1 + n) j.1 then 1 else 0

/-- The symbol `c_d ∈ ZMod p` of Theorem R for `n = p ^ k`: `1 - d` when `(p - 1) ∣ (d - 1)` and
`d ≠ 2 - n`, and `0` otherwise. -/
def theoremRSymbol (p n : ℕ) (d : ℤ) : ZMod p :=
  if ((p : ℤ) - 1) ∣ (d - 1) ∧ d ≠ 2 - (n : ℤ) then ((1 - d : ℤ) : ZMod p) else 0

/-- The `p^k × p^k` Theorem R Toeplitz matrix over `ZMod p`. -/
def theoremRMatrix (p k : ℕ) : Matrix (Fin (p ^ k)) (Fin (p ^ k)) (ZMod p) :=
  fun i j => theoremRSymbol p (p ^ k) ((i.1 : ℤ) - (j.1 : ℤ))

/-- **Claim 5 (`p ≥ 5`):** For every algebraically closed field `F` of prime characteristic
`p ≥ 5`, `E3(F)` consists of exactly the integers `n ≥ 3` other than `p` and `2p`. -/
theorem e3_spectrum_ge_five
    (F : Type) [Field F] [IsAlgClosed F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 5 ≤ p) (n : ℕ) :
    InE3 F n ↔ 3 ≤ n ∧ n ≠ p ∧ n ≠ 2 * p := by
  sorry

/-- **Claim 5 (`p = 3`):** For every algebraically closed field `F` of characteristic `3`, `E3(F)`
consists of exactly the integers `n ≥ 3` other than `3`, `6` and `9`. -/
theorem e3_spectrum_char_three
    (F : Type) [Field F] [IsAlgClosed F] [CharP F 3] (n : ℕ) :
    InE3 F n ↔ 3 ≤ n ∧ n ≠ 3 ∧ n ≠ 6 ∧ n ≠ 9 := by
  sorry

/-- **Claim 1 (Theorem P):** over every field of prime characteristic `p`, `p ∉ E3(F)`. -/
theorem not_inE3_prime (F : Type) [Field F] (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] :
    ¬ InE3 F p := by
  sorry

/-- **Claim 2 (Theorem S):** over every field of prime characteristic `p ≥ 3`, `2p ∉ E3(F)`. -/
theorem not_inE3_two_mul_prime (F : Type) [Field F] (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hp : 3 ≤ p) : ¬ InE3 F (2 * p) := by
  sorry

/-- **Claim 4 (Theorem Q(a)):** over every field of characteristic `3`, `9 ∉ E3(F)`. -/
theorem not_inE3_nine_char_three (F : Type) [Field F] [CharP F 3] : ¬ InE3 F 9 := by
  sorry

/-- **Claim 5 (Existence half, `p ≥ 5`):** For every algebraically closed field `F` of prime
characteristic `p ≥ 5`, every integer `n ≥ 3` outside `{p, 2p}` lies in `E3(F)`. -/
theorem e3_existence_ge_five
    (F : Type) [Field F] [IsAlgClosed F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 5 ≤ p)
    (n : ℕ) (hn : 3 ≤ n) (hnp : n ≠ p) (hn2p : n ≠ 2 * p) :
    InE3 F n := by
  sorry

/-- **Claim 5 (Existence half and `n ≤ 3` exclusions, `p = 3`):** For every algebraically closed
field `F` of characteristic `3`, `1, 2, 3 ∉ E3(F)` and every `n ≥ 3` outside `{3, 6, 9}` lies in
`E3(F)`. -/
theorem e3_existence_char_three
    (F : Type) [Field F] [IsAlgClosed F] [CharP F 3] :
    ¬ InE3 F 1 ∧ ¬ InE3 F 2 ∧ ¬ InE3 F 3 ∧
    ∀ n : ℕ, 3 ≤ n → n ≠ 3 → n ≠ 6 → n ≠ 9 → InE3 F n := by
  sorry

/-- **Claim 3 (Theorem R):** For every prime `p ≥ 5` and integer `k ≥ 2`, the `p^k × p^k`
Toeplitz matrix `theoremRMatrix p k` over `ZMod p` is exotic and satisfies `T^3 = 0`. -/
theorem theorem_R
    (p : ℕ) [Fact (Nat.Prime p)] (hp : 5 ≤ p) (k : ℕ) (hk : 2 ≤ k) :
    IsExoticToeplitz (theoremRMatrix p k) ∧
    theoremRMatrix p k * theoremRMatrix p k * theoremRMatrix p k = 0 := by
  sorry

/-- **Claim 3 (Multiples over any field of characteristic `p ≥ 5`):** For every prime `p ≥ 5`,
field `F` of characteristic `p`, `k ≥ 2`, and `m ≥ 1`, `m * p ^ k ∈ E3(F)`. -/
theorem inE3_prime_pow_mul
    (F : Type) [Field F] (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 5 ≤ p)
    (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    InE3 F (m * p ^ k) := by
  sorry

/-- **Claim 0 (Proposition L0, parts (a)–(c)):** Hole reduction for an algebraically closed field
`F` of odd prime characteristic `p ≥ 3`. -/
theorem prop_L0
    (F : Type) [Field F] [IsAlgClosed F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 3 ≤ p) :
    ((∀ n : ℕ, 3 ≤ n → ¬ p ∣ n → InE3 F n) ∧
     (∀ n : ℕ, 1 ≤ n → p ∣ n → n ≠ p → n ≠ 2 * p → n ≠ p * p → InE3 F n) ∧
     ¬ InE3 F 1 ∧ ¬ InE3 F 2) ∧
    (5 ≤ p → InE3 F 3 ∧ InE3 F 4) ∧
    (p = 3 → ¬ InE3 F 3 ∧ InE3 F 4 ∧ InE3 F 5) := by
  sorry

/-- **Claim 0 (Class criterion):** Over any field `F`, an `(m + 1) × (m + 1)` Toeplitz matrix `T`
lies in a class iff `T^2` is Toeplitz iff `rank [α; β] ≤ 1`. -/
theorem class_criterion
    (F : Type) [Field F] (m : ℕ) (T : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (hT : IsToeplitz T) :
    (IsInClass T ↔ IsToeplitz (T * T)) ∧
    (IsInClass T ↔ Matrix.rank (alphaBetaMatrix T) ≤ 1) := by
  sorry

/-- **Claim 0 (`1, 2 ∉ E3(F)`):** Over any field `F`, neither `1` nor `2` lies in `E3(F)`. -/
theorem not_inE3_one_two (F : Type) [Field F] :
    ¬ InE3 F 1 ∧ ¬ InE3 F 2 := by
  sorry

/-- **Claim 0 (Lemma F4, closure under multiples):** For any field `F` and `k ≥ 1`,
`n ∈ E3(F)` implies `k * n ∈ E3(F)`. -/
theorem inE3_mul (F : Type) [Field F] (n k : ℕ) (hk : 1 ≤ k) (hn : InE3 F n) :
    InE3 F (k * n) := by
  sorry

/-- **Claim 0 (Theorem F(c), rank-two families):** For any algebraically closed field `F` of
prime characteristic `p ≥ 3` and any `n ≥ 3` with `p ∤ n`, `n ∈ E3(F)`. -/
theorem inE3_of_not_dvd
    (F : Type) [Field F] [IsAlgClosed F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 3 ≤ p)
    (n : ℕ) (hn : 3 ≤ n) (hndvd : ¬ p ∣ n) :
    InE3 F n := by
  sorry

/-- **Claim 0 (Theorem G, comb family):** Over any field `F` of prime characteristic `p ≥ 3`,
if `n < p * m` and `2 * p * m ≤ 2 * n + m`, then `W(n, m)` is exotic with `W(n, m)^3 = 0`. -/
theorem combMatrix_exotic_cube_zero
    (F : Type) [Field F] (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 3 ≤ p)
    (n m : ℕ) (hlo : n < p * m) (hhi : 2 * p * m ≤ 2 * n + m) :
    IsExoticToeplitz (combMatrix F n m) ∧
    combMatrix F n m * combMatrix F n m * combMatrix F n m = 0 := by
  sorry

/-- **Claim 0 (Theorem G, cofinite threshold):** Over any field `F` of prime characteristic `p ≥ 3`,
for every `n ≥ p * (2 * p - 1)` (written `2 * p * p ≤ n + p`), `W(n, ⌊n / p⌋ + 1)` is exotic
with cube zero, so `n ∈ E3(F)`. -/
theorem inE3_of_comb_ge
    (F : Type) [Field F] (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 3 ≤ p)
    (n : ℕ) (hn : 2 * p * p ≤ n + p) :
    IsExoticToeplitz (combMatrix F n (n / p + 1)) ∧
    combMatrix F n (n / p + 1) * combMatrix F n (n / p + 1) * combMatrix F n (n / p + 1) = 0 ∧
    InE3 F n := by
  sorry

/-- **Claim 0 (Theorem N3(b)):** In characteristic `3`, every nilpotent `3 × 3` Toeplitz matrix
lies in a class (`IsInClass T`, yielding `3 ∉ E3(F)` via `not_inE3_three_char_three` /
`not_inE3_prime`). -/
theorem nilpotent_three_inClass_char_three
    (F : Type) [Field F] [CharP F 3]
    (T : Matrix (Fin 3) (Fin 3) F) (hT : IsToeplitz T) (hnil : ∃ k : ℕ, T ^ k = 0) :
    IsInClass T := by
  sorry

/-- **Claim 0 (Theorem C4(b), existence direction):** Over any field `F` of characteristic `≠ 2`
in which `-1` is a square, `4 ∈ E3(F)`. -/
theorem inE3_four_of_exists_sq_neg_one
    (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (hi : ∃ i : F, i ^ 2 = -1) :
    InE3 F 4 := by
  sorry

end ToeplitzCubeZeroE3
