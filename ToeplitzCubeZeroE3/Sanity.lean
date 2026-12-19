/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzCubeZeroE3
public import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`ToeplitzCubeZeroE3.Sanity`)

Affirmative and negative unit tests for all eight domain definitions in `Challenge.lean`
(`IsToeplitz`, `IsInClass`, `IsExoticToeplitz`, `InE3`, `alphaBetaMatrix`, `combMatrix`,
`theoremRSymbol`, `theoremRMatrix`) and exact hypothesis-satisfiability witnesses for all eighteen
compared theorems.
-/

@[expose] public section

namespace ToeplitzCubeZeroE3.Sanity

open ToeplitzCubeZeroE3

/-- `5` is prime, so `ZMod 5` is a field in the tests below. -/
local instance factPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Standard `3 × 3` exotic cube-zero Toeplitz witness over `ZMod 5`. -/
def T0_mod5 : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  ![![0, 1, 1], ![2, 0, 1], ![-4, 2, 0]]

/-- Affirmative `IsToeplitz` test: `T0_mod5` is Toeplitz. -/
theorem isToeplitz_T0_mod5 : IsToeplitz T0_mod5 := by
  intro i₁ j₁ i₂ j₂ hij
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    first | rfl | exact absurd hij (by decide)

/-- Negative `IsToeplitz` test: `diag(1, 0)` is not Toeplitz. -/
theorem not_isToeplitz_diag : ¬ IsToeplitz (![![1, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
  intro h
  have h0 := h 0 0 1 1 (by decide)
  revert h0
  decide

/-- Affirmative `IsInClass` test: the zero `3 × 3` matrix lies in a class. -/
theorem isInClass_zero_mod5 : IsInClass (0 : Matrix (Fin 3) (Fin 3) (ZMod 5)) := by
  left
  intro i j _
  rfl

/-- Negative `IsInClass` test: `T0_mod5` does not lie in any class. -/
theorem not_isInClass_T0_mod5 : ¬ IsInClass T0_mod5 := by
  rw [isInClass_iff_minors_zero T0_mod5 isToeplitz_T0_mod5]
  intro hmin
  have hm := hmin 0 1
  revert hm
  decide

/-- Affirmative `IsExoticToeplitz` test: `T0_mod5` is an exotic Toeplitz matrix. -/
theorem isExoticToeplitz_T0_mod5 : IsExoticToeplitz T0_mod5 :=
  ⟨isToeplitz_T0_mod5, not_isInClass_T0_mod5⟩

/-- Negative `IsExoticToeplitz` test: the zero `3 × 3` matrix is not exotic. -/
theorem not_isExoticToeplitz_zero_mod5 :
    ¬ IsExoticToeplitz (0 : Matrix (Fin 3) (Fin 3) (ZMod 5)) := by
  intro h
  exact h.2 isInClass_zero_mod5

/-- Affirmative `InE3` test: `3 ∈ E3(ZMod 5)`. -/
theorem inE3_three_mod5 : InE3 (ZMod 5) 3 :=
  inE3_three_of_six_ne_zero (ZMod 5) (by decide)

/-- Negative `InE3` test: `3 ∉ E3(ZMod 3)`. -/
theorem not_inE3_three_mod3 : ¬ InE3 (ZMod 3) 3 :=
  not_inE3_three_char_three (ZMod 3)

/-- Affirmative `alphaBetaMatrix` test: `(0, 0)` entry of `[α; β]` for `T0_mod5` is `2`. -/
theorem alphaBetaMatrix_T0_mod5_00 : alphaBetaMatrix T0_mod5 0 0 = 2 := by
  decide

/-- Negative `alphaBetaMatrix` test: `(0, 0)` entry of `[α; β]` for `T0_mod5` is nonzero. -/
theorem alphaBetaMatrix_T0_mod5_00_ne_zero : alphaBetaMatrix T0_mod5 0 0 ≠ 0 := by
  decide

/-- Affirmative `combMatrix` test: `W(5, 2)` over `ZMod 3` has `(0, 1)` entry `1`. -/
theorem combMatrix_5_2_01 : combMatrix (ZMod 3) 5 2 0 1 = 1 := by
  decide

/-- Negative `combMatrix` test: `W(5, 2)` over `ZMod 3` has `(0, 0)` entry `≠ 1`. -/
theorem combMatrix_5_2_00_ne_one : combMatrix (ZMod 3) 5 2 0 0 ≠ 1 := by
  decide

/-- Affirmative `theoremRSymbol` test: `c_5 = 1` at `p = 5, n = 25`. -/
theorem theoremRSymbol_5_25_5 : theoremRSymbol 5 25 5 = 1 := by
  decide

/-- Negative `theoremRSymbol` test: `c_10 ≠ 1` at `p = 5, n = 25`. -/
theorem theoremRSymbol_5_25_10_ne_one : theoremRSymbol 5 25 10 ≠ 1 := by
  decide

/-- Affirmative `theoremRMatrix` test: `(5, 0)` entry at `p = 5, k = 2` is `1`. -/
theorem theoremRMatrix_5_2_5_0 : theoremRMatrix 5 2 ⟨5, by decide⟩ ⟨0, by decide⟩ = 1 := by
  decide

/-- Negative `theoremRMatrix` test: `(10, 0)` entry at `p = 5, k = 2` is `≠ 1`. -/
theorem theoremRMatrix_5_2_10_0_ne_one :
    theoremRMatrix 5 2 ⟨10, by decide⟩ ⟨0, by decide⟩ ≠ 1 := by
  decide

/-! ### Exact hypothesis-satisfiability witnesses for all 18 compared theorems -/

theorem witness_e3_spectrum_ge_five :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F)
      (p : ℕ) (_ : Fact (Nat.Prime p)) (_ : CharP F p) (_ : 5 ≤ p) (_ : ℕ), True := by
  exact ⟨AlgebraicClosure (ZMod 5), inferInstance, inferInstance,
    5, inferInstance, inferInstance, by decide, 5, trivial⟩

theorem witness_e3_spectrum_char_three :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharP F 3) (_ : ℕ), True := by
  exact ⟨AlgebraicClosure (ZMod 3), inferInstance, inferInstance, inferInstance, 9, trivial⟩

theorem witness_not_inE3_prime :
    ∃ (F : Type) (_ : Field F) (p : ℕ) (_ : Fact (Nat.Prime p)) (_ : CharP F p), True := by
  exact ⟨ZMod 5, inferInstance, 5, inferInstance, inferInstance, trivial⟩

theorem witness_not_inE3_two_mul_prime :
    ∃ (F : Type) (_ : Field F) (p : ℕ) (_ : Fact (Nat.Prime p)) (_ : CharP F p)
      (_ : 3 ≤ p), True := by
  exact ⟨ZMod 3, inferInstance, 3, inferInstance, inferInstance, by decide, trivial⟩

theorem witness_not_inE3_nine_char_three :
    ∃ (F : Type) (_ : Field F) (_ : CharP F 3), True := by
  exact ⟨ZMod 3, inferInstance, inferInstance, trivial⟩

theorem witness_e3_existence_ge_five :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F)
      (p : ℕ) (_ : Fact (Nat.Prime p)) (_ : CharP F p) (_ : 5 ≤ p)
      (n : ℕ) (_ : 3 ≤ n) (_ : n ≠ p) (_ : n ≠ 2 * p), True := by
  exact ⟨AlgebraicClosure (ZMod 5), inferInstance, inferInstance,
    5, inferInstance, inferInstance, by decide, 3, by decide, by decide, by decide, trivial⟩

theorem witness_e3_existence_char_three :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharP F 3), True := by
  exact ⟨AlgebraicClosure (ZMod 3), inferInstance, inferInstance, inferInstance, trivial⟩

theorem witness_theorem_R :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)) (_ : 5 ≤ p) (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨5, ⟨by decide⟩, by decide, 2, by decide, trivial⟩

theorem witness_inE3_prime_pow_mul :
    ∃ (F : Type) (_ : Field F) (p : ℕ) (_ : Fact (Nat.Prime p)) (_ : CharP F p)
      (_ : 5 ≤ p) (k m : ℕ) (_ : 2 ≤ k) (_ : 1 ≤ m), True := by
  exact ⟨ZMod 5, inferInstance, 5, inferInstance, inferInstance,
    by decide, 2, 1, by decide, by decide, trivial⟩

theorem witness_prop_L0 :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F)
      (p : ℕ) (_ : Fact (Nat.Prime p)) (_ : CharP F p) (_ : 3 ≤ p), True := by
  exact ⟨AlgebraicClosure (ZMod 3), inferInstance, inferInstance,
    3, inferInstance, inferInstance, by decide, trivial⟩

theorem witness_class_criterion :
    ∃ (F : Type) (_ : Field F) (m : ℕ) (T : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
      (_ : IsToeplitz T), True := by
  exact ⟨ZMod 5, inferInstance, 2, T0_mod5, isToeplitz_T0_mod5, trivial⟩

theorem witness_not_inE3_one_two :
    ∃ (F : Type) (_ : Field F), True := by
  exact ⟨ZMod 5, inferInstance, trivial⟩

theorem witness_inE3_mul :
    ∃ (F : Type) (_ : Field F) (n k : ℕ) (_ : 1 ≤ k) (_ : InE3 F n), True := by
  exact ⟨ZMod 5, inferInstance, 3, 2, by decide, inE3_three_mod5, trivial⟩

theorem witness_inE3_of_not_dvd :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F)
      (p : ℕ) (_ : Fact (Nat.Prime p)) (_ : CharP F p) (_ : 3 ≤ p)
      (n : ℕ) (_ : 3 ≤ n) (_ : ¬ p ∣ n), True := by
  exact ⟨AlgebraicClosure (ZMod 3), inferInstance, inferInstance,
    3, inferInstance, inferInstance, by decide, 4, by decide, by decide, trivial⟩

theorem witness_combMatrix_exotic_cube_zero :
    ∃ (F : Type) (_ : Field F) (p : ℕ) (_ : Fact (Nat.Prime p)) (_ : CharP F p)
      (_ : 3 ≤ p) (n m : ℕ) (_ : n < p * m) (_ : 2 * p * m ≤ 2 * n + m), True := by
  exact ⟨ZMod 3, inferInstance, 3, inferInstance, inferInstance,
    by decide, 5, 2, by decide, by decide, trivial⟩

theorem witness_inE3_of_comb_ge :
    ∃ (F : Type) (_ : Field F) (p : ℕ) (_ : Fact (Nat.Prime p)) (_ : CharP F p)
      (_ : 3 ≤ p) (n : ℕ) (_ : 2 * p * p ≤ n + p), True := by
  exact ⟨ZMod 3, inferInstance, 3, inferInstance, inferInstance,
    by decide, 15, by decide, trivial⟩

theorem witness_nilpotent_three_inClass_char_three :
    ∃ (F : Type) (_ : Field F) (_ : CharP F 3)
      (T : Matrix (Fin 3) (Fin 3) F) (_ : IsToeplitz T) (_ : ∃ k : ℕ, T ^ k = 0), True := by
  exact ⟨ZMod 3, inferInstance, inferInstance, 0,
    fun _ _ _ _ _ => rfl, ⟨1, pow_one 0⟩, trivial⟩

theorem witness_inE3_four_of_exists_sq_neg_one :
    ∃ (F : Type) (_ : Field F) (_ : (2 : F) ≠ 0) (_ : ∃ i : F, i ^ 2 = -1), True := by
  exact ⟨ZMod 5, inferInstance, by decide, ⟨2, by decide⟩, trivial⟩

end ToeplitzCubeZeroE3.Sanity
