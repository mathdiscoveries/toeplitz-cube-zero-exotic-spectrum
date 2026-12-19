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
# Core Definitions (`ToeplitzCubeZeroE3.Defs`)

Specification definitions matching `Challenge.lean` verbatim.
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

end ToeplitzCubeZeroE3
