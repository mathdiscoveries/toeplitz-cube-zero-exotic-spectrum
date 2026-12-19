/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ToeplitzCubeZeroE3.Basic
public import ToeplitzCubeZeroE3.Defs

/-!
# Infinite Families: Rank-Two and Comb Matrices (`ToeplitzCubeZeroE3.Families`)

Proves:
- **Lemma F1:** rank-two matrix cube identity (`rank_two_cube_zero`)
- **Lemma F2 / F3 / F5 / Theorem F(c):** difference matrix `D_n` and geometric matrix `T_ρ`,
  establishing `inE3_of_not_dvd` (`n ∈ E3(F)` for algebraically closed `F` of odd prime char `p`
  whenever `n ≥ 3` and `p ∤ n`)
- **Lemma G1 / Theorem G:** comb family `combMatrix F n m` (`combMatrix_exotic_cube_zero` and
  `inE3_of_comb_ge`)
-/

@[expose] public section

namespace ToeplitzCubeZeroE3

open Matrix Polynomial

/-- **Lemma F1:** If `T = u₁ v₁ᵀ + u₂ v₂ᵀ` has trace-zero, determinant-zero `2 × 2` Gram matrix
`M = [[v₁·u₁, v₁·u₂], [v₂·u₁, v₂·u₂]]`, then `T^3 = 0`. -/
theorem rank_two_cube_zero {F : Type} [CommRing F] {n : ℕ}
    (u₁ u₂ v₁ v₂ : Fin n → F)
    (htr : (∑ k : Fin n, v₁ k * u₁ k) + (∑ k : Fin n, v₂ k * u₂ k) = 0)
    (hdet : (∑ k : Fin n, v₁ k * u₁ k) * (∑ k : Fin n, v₂ k * u₂ k) -
      (∑ k : Fin n, v₁ k * u₂ k) * (∑ k : Fin n, v₂ k * u₁ k) = 0) :
    let T : Matrix (Fin n) (Fin n) F := fun i j => u₁ i * v₁ j + u₂ i * v₂ j
    T * T * T = 0 := by
  intro T
  set a : F := ∑ k : Fin n, v₁ k * u₁ k
  set b : F := ∑ k : Fin n, v₁ k * u₂ k
  set c : F := ∑ k : Fin n, v₂ k * u₁ k
  set d : F := ∑ k : Fin n, v₂ k * u₂ k
  have hT2 : ∀ i j : Fin n,
      (T * T) i j = u₁ i * (a * v₁ j + b * v₂ j) + u₂ i * (c * v₁ j + d * v₂ j) := by
    intro i j
    rw [Matrix.mul_apply]
    dsimp only [T]
    have hexp : ∀ k : Fin n,
        (u₁ i * v₁ k + u₂ i * v₂ k) * (u₁ k * v₁ j + u₂ k * v₂ j) =
          (u₁ i * v₁ j) * (v₁ k * u₁ k) + (u₁ i * v₂ j) * (v₁ k * u₂ k) +
          (u₂ i * v₁ j) * (v₂ k * u₁ k) + (u₂ i * v₂ j) * (v₂ k * u₂ k) := fun k => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp_rw [hT2]
  dsimp only [T]
  have hexp3 : ∀ k : Fin n,
      (u₁ i * (a * v₁ k + b * v₂ k) + u₂ i * (c * v₁ k + d * v₂ k)) *
        (u₁ k * v₁ j + u₂ k * v₂ j) =
      (u₁ i * a * v₁ j) * (v₁ k * u₁ k) + (u₁ i * b * v₁ j) * (v₂ k * u₁ k) +
      (u₁ i * a * v₂ j) * (v₁ k * u₂ k) + (u₁ i * b * v₂ j) * (v₂ k * u₂ k) +
      (u₂ i * c * v₁ j) * (v₁ k * u₁ k) + (u₂ i * d * v₁ j) * (v₂ k * u₁ k) +
      (u₂ i * c * v₂ j) * (v₁ k * u₂ k) + (u₂ i * d * v₂ j) * (v₂ k * u₂ k) := fun k => by ring
  simp_rw [hexp3, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination
    (u₁ i * v₁ j * a + u₁ i * v₂ j * b + u₂ i * v₁ j * c + u₂ i * v₂ j * d) * htr -
    (u₁ i * v₁ j + u₂ i * v₂ j) * hdet

/-- Closed form for `2 * ∑_{i < n} i` in `ℤ`. -/
theorem two_mul_sum_fin_int (n : ℕ) :
    2 * (∑ i : Fin n, (i.1 : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    linarith

/-- Closed form for `6 * ∑_{i < n} i^2` in `ℤ`. -/
theorem six_mul_sum_sq_fin_int (n : ℕ) :
    6 * (∑ i : Fin n, (i.1 : ℤ) ^ 2) = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    linarith [ih]

/-- Integer `N_n = n * s₂ - s₁^2 = n^2 (n^2 - 1) / 12` without integer division. -/
def Nval (n : ℕ) : ℤ :=
  (n : ℤ) * (∑ i : Fin n, (i.1 : ℤ) ^ 2) - (∑ i : Fin n, (i.1 : ℤ)) ^ 2

theorem twelve_mul_Nval (n : ℕ) :
    12 * Nval n = (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) := by
  have h1 := two_mul_sum_fin_int n
  have h2 := six_mul_sum_sq_fin_int n
  unfold Nval
  linear_combination 2 * (n : ℤ) * h2 -
    (3 * (2 * (∑ i : Fin n, (i.1 : ℤ)) + (n : ℤ) * ((n : ℤ) - 1))) * h1

/-- Difference Toeplitz matrix `D_n(i, j) = i - j`. -/
def diffMatrix (F : Type) [Field F] (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  fun i j => (i.1 : F) - (j.1 : F)

theorem diffMatrix_isToeplitz (F : Type) [Field F] (n : ℕ) :
    IsToeplitz (diffMatrix F n) := by
  intro i₁ j₁ i₂ j₂ hij
  have h : ((i₁.1 + j₂.1 : ℕ) : F) = ((i₂.1 + j₁.1 : ℕ) : F) := by rw [hij]
  push_cast at h
  simp only [diffMatrix]
  linear_combination h

theorem diffMatrix_not_isInClass (F : Type) [Field F] {n : ℕ} (hn : 3 ≤ n) (hnF : (n : F) ≠ 0) :
    ¬ IsInClass (diffMatrix F n) := by
  rcases n with _ | m
  · omega
  rw [isInClass_iff_minors_zero (diffMatrix F (m + 1)) (diffMatrix_isToeplitz F (m + 1))]
  intro hmin
  have hm2 : 2 ≤ m := by omega
  let k₁ : Fin m := ⟨0, by omega⟩
  let k₂ : Fin m := ⟨1, by omega⟩
  have h := hmin k₁ k₂
  simp only [diffMatrix, k₁, k₂, Fin.val_succ, Fin.val_rev, Fin.val_zero] at h
  have h1 : (m - (1 + 1) + 1 : ℕ) = m - 1 := by omega
  have h2 : (m - (0 + 1) + 1 : ℕ) = m := by omega
  rw [h1, h2] at h
  have hmcast : ((m - 1 : ℕ) : F) = (m : F) - 1 := by
    have h' : ((m - 1 + 1 : ℕ) : F) = (m : F) := by rw [show m - 1 + 1 = m by omega]
    push_cast at h'
    linear_combination h'
  rw [hmcast] at h
  apply hnF
  have : ((m + 1 : ℕ) : F) = (m : F) + 1 := by push_cast; ring
  rw [this]
  linear_combination h

theorem diffMatrix_cube_zero (F : Type) [Field F] (n : ℕ) (hN : (Nval n : F) = 0) :
    diffMatrix F n * diffMatrix F n * diffMatrix F n = 0 := by
  have heq : diffMatrix F n = fun i j => (i.1 : F) * 1 + 1 * (-(j.1 : F)) := by
    ext i j; simp [diffMatrix]; ring
  rw [heq]
  apply rank_two_cube_zero
  · simp [Finset.sum_neg_distrib]
  · have hsum1 : (∑ k : Fin n, (k.1 : F)) = ((∑ k : Fin n, (k.1 : ℤ)) : F) := by
      push_cast; rfl
    have hsum2 : (∑ k : Fin n, (k.1 : F) ^ 2) = ((∑ k : Fin n, (k.1 : ℤ) ^ 2) : F) := by
      push_cast; rfl
    have h1 : (∑ k : Fin n, (1 : F) * (k.1 : F)) = ((∑ k : Fin n, (k.1 : ℤ)) : F) := by
      simpa using hsum1
    have h2 : (∑ k : Fin n, (-(k.1 : F)) * 1) = -((∑ k : Fin n, (k.1 : ℤ)) : F) := by
      simp [Finset.sum_neg_distrib, hsum1]
    have h3 : (∑ k : Fin n, (1 : F) * 1) = (n : F) := by simp
    have h4 : (∑ k : Fin n, (-(k.1 : F)) * (k.1 : F)) = -((∑ k : Fin n, (k.1 : ℤ) ^ 2) : F) := by
      have : ∀ k : Fin n, (-(k.1 : F)) * (k.1 : F) = -((k.1 : F) ^ 2) := fun k => by ring
      simp_rw [this, Finset.sum_neg_distrib, hsum2]
    rw [h1, h2, h3, h4]
    have hN' : (n : F) * ((∑ k : Fin n, (k.1 : ℤ) ^ 2) : F) -
        ((∑ k : Fin n, (k.1 : ℤ)) : F) ^ 2 = 0 := by
      simpa [Nval] using hN
    linear_combination hN'

/-- Geometric Toeplitz matrix `T_ρ(i, j) = 1 - ρ^i * (ρ^j)⁻¹`. -/
def geomMatrix {F : Type} [Field F] (ρ : F) (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  fun i j => 1 - ρ ^ i.1 * (ρ ^ j.1)⁻¹

theorem geomMatrix_isToeplitz {F : Type} [Field F] {ρ : F} (hρ0 : ρ ≠ 0) (n : ℕ) :
    IsToeplitz (geomMatrix ρ n) := by
  intro i₁ j₁ i₂ j₂ hij
  simp only [geomMatrix]
  congr 1
  have h1 : ρ ^ j₁.1 ≠ 0 := pow_ne_zero _ hρ0
  have h2 : ρ ^ j₂.1 ≠ 0 := pow_ne_zero _ hρ0
  have hpow : ρ ^ i₁.1 * ρ ^ j₂.1 = ρ ^ i₂.1 * ρ ^ j₁.1 := by
    rw [← pow_add, ← pow_add, hij]
  field_simp [h1, h2]
  exact hpow.trans (mul_comm _ _)

theorem geomMatrix_not_isInClass {F : Type} [Field F] {ρ : F} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    {n : ℕ} (hn : 3 ≤ n) (hρn : ρ ^ n ≠ 1) :
    ¬ IsInClass (geomMatrix ρ n) := by
  rcases n with _ | m
  · omega
  rw [isInClass_iff_minors_zero (geomMatrix ρ (m + 1)) (geomMatrix_isToeplitz hρ0 (m + 1))]
  intro hmin
  let k₁ : Fin m := ⟨0, by omega⟩
  let k₂ : Fin m := ⟨1, by omega⟩
  have h := hmin k₁ k₂
  simp only [geomMatrix, k₁, k₂, Fin.val_succ, Fin.val_rev, Fin.val_zero, pow_zero, inv_one,
    mul_one, one_mul] at h
  have h1 : (m - (1 + 1) + 1 : ℕ) = m - 1 := by omega
  have h2 : (m - (0 + 1) + 1 : ℕ) = m := by omega
  rw [h1, h2] at h
  have hpm1 : ρ ^ (m + 1) ≠ 0 := pow_ne_zero _ hρ0
  have hpm : ρ ^ m ≠ 0 := pow_ne_zero _ hρ0
  have hpm_sub : ρ ^ (m - 1) ≠ 0 := pow_ne_zero _ hρ0
  have hstep1 : ρ ^ (m - 1) * ρ ^ 2 = ρ ^ (m + 1) := by
    rw [← pow_add]; congr 1; omega
  have hstep2 : ρ ^ m * ρ = ρ ^ (m + 1) := by
    rw [← pow_succ]
  have hinv1 : (ρ ^ (m - 1))⁻¹ = ρ ^ 2 * (ρ ^ (m + 1))⁻¹ := by
    field_simp [hpm_sub, hpm1]; exact hstep1.symm
  have hinv2 : (ρ ^ m)⁻¹ = ρ * (ρ ^ (m + 1))⁻¹ := by
    field_simp [hpm, hpm1]; exact hstep2.symm
  rw [hinv1, hinv2] at h
  have hfac : ρ * (ρ - 1) * (1 - (ρ ^ (m + 1))⁻¹) = 0 := by
    linear_combination h
  have hne1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
  have hne2 : 1 - (ρ ^ (m + 1))⁻¹ ≠ 0 := by
    intro hz
    have heq : (ρ ^ (m + 1))⁻¹ = 1 := by linear_combination -hz
    have : ρ ^ (m + 1) = 1 := by
      have := congr_arg Inv.inv heq
      simpa using this
    exact hρn this
  exact mul_ne_zero (mul_ne_zero hρ0 hne1) hne2 hfac

theorem geomMatrix_cube_zero {F : Type} [Field F] {ρ : F} (hρ0 : ρ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hQ : (∑ k : Fin n, ρ ^ k.1) ^ 2 = (n : F) ^ 2 * ρ ^ (n - 1)) :
    geomMatrix ρ n * geomMatrix ρ n * geomMatrix ρ n = 0 := by
  have heq : geomMatrix ρ n = fun i j => 1 * 1 + ρ ^ i.1 * (-(ρ ^ j.1)⁻¹) := by
    ext i j; simp [geomMatrix]; ring
  rw [heq]
  apply rank_two_cube_zero
  · have h1 : (∑ k : Fin n, (1 : F) * 1) = (n : F) := by simp
    have h2 : (∑ k : Fin n, (-(ρ ^ k.1)⁻¹) * ρ ^ k.1) = -(n : F) := by
      have : ∀ k : Fin n, (-(ρ ^ k.1)⁻¹) * ρ ^ k.1 = -1 := fun k => by
        rw [neg_mul, inv_mul_cancel₀ (pow_ne_zero _ hρ0)]
      simp [this]
    rw [h1, h2, add_neg_cancel]
  · have h1 : (∑ k : Fin n, (1 : F) * 1) = (n : F) := by simp
    have h2 : (∑ k : Fin n, (-(ρ ^ k.1)⁻¹) * ρ ^ k.1) = -(n : F) := by
      have : ∀ k : Fin n, (-(ρ ^ k.1)⁻¹) * ρ ^ k.1 = -1 := fun k => by
        rw [neg_mul, inv_mul_cancel₀ (pow_ne_zero _ hρ0)]
      simp [this]
    have h3 : (∑ k : Fin n, (1 : F) * ρ ^ k.1) = ∑ k : Fin n, ρ ^ k.1 := by simp
    have hrev : (∑ k : Fin n, (ρ ^ k.1)⁻¹) = (ρ ^ (n - 1))⁻¹ * ∑ k : Fin n, ρ ^ k.1 := by
      rw [Finset.mul_sum]
      have hbi : (∑ k : Fin n, (ρ ^ (n - 1))⁻¹ * ρ ^ k.1) =
          ∑ k : Fin n, (ρ ^ (n - 1))⁻¹ * ρ ^ k.rev.1 := by
        symm
        exact Fintype.sum_equiv (Equiv.ofBijective Fin.rev
          ⟨Fin.rev_injective, Fin.rev_surjective⟩) _ _ (fun _ => rfl)
      rw [hbi]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpow : ρ ^ k.1 * ρ ^ k.rev.1 = ρ ^ (n - 1) := by
        rw [← pow_add]; congr 1; simp [Fin.val_rev]; omega
      have hpk : ρ ^ k.1 ≠ 0 := pow_ne_zero _ hρ0
      have hpn : ρ ^ (n - 1) ≠ 0 := pow_ne_zero _ hρ0
      field_simp [hpk, hpn]
      exact hpow.symm
    have h4 : (∑ k : Fin n, (-(ρ ^ k.1)⁻¹) * 1) = -((ρ ^ (n - 1))⁻¹ * ∑ k : Fin n, ρ ^ k.1) := by
      simp [Finset.sum_neg_distrib, hrev]
    rw [h1, h2, h3, h4]
    have hpn : ρ ^ (n - 1) ≠ 0 := pow_ne_zero _ hρ0
    field_simp [hpn]
    linear_combination hQ

/-- **Lemma F5:** Existence of `R_n ∈ ℤ[X]`, monic of degree `2n - 4`, with
`Q_n(1 + Y) = Y^2 * R_n(Y)` and `R_n(0) = N_n`. -/
theorem exists_R_poly (n : ℕ) (hn : 3 ≤ n) :
    let hZ : ℤ[X] := ∑ k ∈ Finset.range n, (Polynomial.X : ℤ[X]) ^ k
    let QZ : ℤ[X] := hZ ^ 2 - Polynomial.C ((n : ℤ) ^ 2) * (Polynomial.X : ℤ[X]) ^ (n - 1)
    ∃ RZ : ℤ[X],
      RZ.Monic ∧
      RZ.natDegree = 2 * n - 4 ∧
      RZ.eval 0 = Nval n ∧
      QZ.comp (Polynomial.X + 1) = (Polynomial.X : ℤ[X]) ^ 2 * RZ := by
  intro hZ QZ
  set PZ : ℤ[X] := QZ.comp (Polynomial.X + 1)
  have hh_eval1 : hZ.eval 1 = (n : ℤ) := by
    simp [hZ, Polynomial.eval_finsetSum]
  have hh_deriv : Polynomial.derivative hZ =
      ∑ k ∈ Finset.range n, Polynomial.C (k : ℤ) * (Polynomial.X : ℤ[X]) ^ (k - 1) := by
    simp only [hZ, map_sum, Polynomial.derivative_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hh_d1 : (Polynomial.derivative hZ).eval 1 = ∑ i : Fin n, (i.1 : ℤ) := by
    rw [hh_deriv, Polynomial.eval_finsetSum]
    simp [Fin.sum_univ_eq_sum_range]
  have hh_d2 : (Polynomial.derivative (Polynomial.derivative hZ)).eval 1 =
      (∑ i : Fin n, (i.1 : ℤ) ^ 2) - (∑ i : Fin n, (i.1 : ℤ)) := by
    rw [hh_deriv]
    simp only [map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, one_pow, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℤ) ^ 2),
      Fin.sum_univ_eq_sum_range (fun k => (k : ℤ)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases k with _ | k
    · simp
    · push_cast; ring
  have hQ_eval1 : QZ.eval 1 = 0 := by
    simp [QZ, hh_eval1]
  have hQ_d1 : (Polynomial.derivative QZ).eval 1 = 0 := by
    have hd : Polynomial.derivative QZ =
        2 * hZ * Polynomial.derivative hZ -
          Polynomial.C ((n : ℤ) ^ 2) * (Polynomial.C ((n - 1 : ℕ) : ℤ) *
            (Polynomial.X : ℤ[X]) ^ (n - 2)) := by
      simp only [QZ, map_sub, Polynomial.derivative_pow, Polynomial.derivative_C_mul]
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub]
      simp
    rw [hd]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, hh_eval1, hh_d1]
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hcast]
    have hs1 := two_mul_sum_fin_int n
    linear_combination (n : ℤ) * hs1
  have hQ_d2 : (Polynomial.derivative (Polynomial.derivative QZ)).eval 1 = 2 * Nval n := by
    have hd1 : Polynomial.derivative QZ =
        2 * hZ * Polynomial.derivative hZ -
          Polynomial.C ((n : ℤ) ^ 2 * ((n - 1 : ℕ) : ℤ)) * (Polynomial.X : ℤ[X]) ^ (n - 2) := by
      simp only [QZ, map_sub, Polynomial.derivative_pow, Polynomial.derivative_C_mul, map_mul]
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub]
      simp [mul_assoc]
    have hd2 : Polynomial.derivative (Polynomial.derivative QZ) =
        2 * (Polynomial.derivative hZ) ^ 2 + 2 * hZ * Polynomial.derivative (Polynomial.derivative hZ) -
          Polynomial.C ((n : ℤ) ^ 2 * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ)) *
            (Polynomial.X : ℤ[X]) ^ (n - 3) := by
      rw [hd1]
      simp only [map_sub, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        Polynomial.derivative_X, mul_one]
      have hsub : n - 2 - 1 = n - 3 := by omega
      rw [hsub, Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_ofNat]
      simp only [zero_mul, zero_add, map_mul, Polynomial.C_eq_natCast]
      ring
    rw [hd2]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, one_pow, mul_one,
      hh_eval1, hh_d1, hh_d2]
    have hc1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hc2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [hc1, hc2]
    have hs1 := two_mul_sum_fin_int n
    have hs2 := six_mul_sum_sq_fin_int n
    have hN := twelve_mul_Nval n
    have h6 : 6 * (2 * (∑ i : Fin n, (i.1 : ℤ)) ^ 2 +
        2 * (n : ℤ) * ((∑ i : Fin n, (i.1 : ℤ) ^ 2) - ∑ i : Fin n, (i.1 : ℤ)) -
        (n : ℤ) ^ 2 * ((n : ℤ) - 1) * ((n : ℤ) - 2)) = 6 * (2 * Nval n) := by
      linear_combination
        (3 * (2 * (∑ i : Fin n, (i.1 : ℤ)) + (n : ℤ) * ((n : ℤ) - 1)) - 6 * (n : ℤ)) * hs1 +
        2 * (n : ℤ) * hs2 - hN
    linarith
  have hP0 : PZ.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simpa using hQ_eval1
  have hP1 : PZ.coeff 1 = 0 := by
    have hdP : Polynomial.derivative PZ = (Polynomial.derivative QZ).comp (Polynomial.X + 1) := by
      simp [PZ, Polynomial.derivative_comp]
    have h1 : (Polynomial.derivative PZ).eval 0 = PZ.coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    rw [← h1, hdP, Polynomial.eval_comp]
    simpa using hQ_d1
  have hP2 : PZ.coeff 2 = Nval n := by
    have hdP2 : Polynomial.derivative (Polynomial.derivative PZ) =
        (Polynomial.derivative (Polynomial.derivative QZ)).comp (Polynomial.X + 1) := by
      simp [PZ, Polynomial.derivative_comp]
    have h2 : (Polynomial.derivative (Polynomial.derivative PZ)).eval 0 = 2 * PZ.coeff 2 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
        Polynomial.coeff_derivative]
      norm_num; ring
    have hev : (Polynomial.derivative (Polynomial.derivative PZ)).eval 0 = 2 * Nval n := by
      rw [hdP2, Polynomial.eval_comp]
      simpa using hQ_d2
    linarith
  let RZ : ℤ[X] := PZ.divX.divX
  have hPZ_eq : PZ = (Polynomial.X : ℤ[X]) ^ 2 * RZ := by
    have hstep1 : (Polynomial.X : ℤ[X]) * PZ.divX = PZ := by
      have h := Polynomial.X_mul_divX_add PZ
      rw [hP0, map_zero, add_zero] at h
      exact h
    have hdivX0 : PZ.divX.coeff 0 = 0 := by
      rw [Polynomial.coeff_divX]; exact hP1
    have hstep2 : (Polynomial.X : ℤ[X]) * RZ = PZ.divX := by
      have h := Polynomial.X_mul_divX_add PZ.divX
      rw [hdivX0, map_zero, add_zero] at h
      exact h
    calc PZ = Polynomial.X * PZ.divX := hstep1.symm
      _ = Polynomial.X * (Polynomial.X * RZ) := by rw [hstep2]
      _ = Polynomial.X ^ 2 * RZ := by ring
  have hR_eval0 : RZ.eval 0 = Nval n := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, Polynomial.coeff_divX]
    exact hP2
  have hh_deg : hZ.natDegree = n - 1 ∧ hZ.Monic := by
    have hsplit : hZ = (∑ k ∈ Finset.range (n - 1), (Polynomial.X : ℤ[X]) ^ k) +
        (Polynomial.X : ℤ[X]) ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [show hZ = ∑ k ∈ Finset.range n, (Polynomial.X : ℤ[X]) ^ k from rfl, hn1]
      exact Finset.sum_range_succ _ _
    have hlt : (∑ k ∈ Finset.range (n - 1), (Polynomial.X : ℤ[X]) ^ k).degree <
        ((Polynomial.X : ℤ[X]) ^ (n - 1)).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro k hk
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)
    rw [hsplit]
    constructor
    · rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, Polynomial.natDegree_X_pow]
    · exact (Polynomial.monic_X_pow (n - 1)).add_of_right hlt
  have hQ_deg : QZ.natDegree = 2 * n - 2 ∧ QZ.Monic := by
    have hsq_deg : (hZ ^ 2).natDegree = 2 * n - 2 := by
      rw [hh_deg.2.natDegree_pow, hh_deg.1]; omega
    have hsq_monic : (hZ ^ 2).Monic := hh_deg.2.pow 2
    have hlt : (Polynomial.C ((n : ℤ) ^ 2) * (Polynomial.X : ℤ[X]) ^ (n - 1)).degree <
        (hZ ^ 2).degree := by
      rw [Polynomial.degree_eq_natDegree hsq_monic.ne_zero, hsq_deg]
      refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
      exact_mod_cast (show n - 1 < 2 * n - 2 by omega)
    constructor
    · rw [show QZ = hZ ^ 2 - Polynomial.C ((n : ℤ) ^ 2) * Polynomial.X ^ (n - 1) from rfl,
        sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg])]
      exact hsq_deg
    · rw [show QZ = hZ ^ 2 - Polynomial.C ((n : ℤ) ^ 2) * Polynomial.X ^ (n - 1) from rfl]
      exact hsq_monic.sub_of_left hlt
  have hX1_monic : ((Polynomial.X : ℤ[X]) + 1).Monic := by
    exact Polynomial.monic_X_add_C 1
  have hX1_deg : ((Polynomial.X : ℤ[X]) + 1).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  have hP_monic : PZ.Monic := hQ_deg.2.comp hX1_monic (by rw [hX1_deg]; omega)
  have hP_deg : PZ.natDegree = 2 * n - 2 := by
    rw [Polynomial.natDegree_comp, hQ_deg.1, hX1_deg, mul_one]
  have hR_ne : RZ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hPZ_eq
    exact hP_monic.ne_zero hPZ_eq
  have hR_monic : RZ.Monic := by
    have hlc : PZ.leadingCoeff = 1 := hP_monic
    rw [hPZ_eq, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_pow 2).leadingCoeff, one_mul] at hlc
    exact hlc
  have hR_deg : RZ.natDegree = 2 * n - 4 := by
    have hd := hP_deg
    rw [hPZ_eq, Polynomial.natDegree_mul (Polynomial.monic_X_pow 2).ne_zero hR_ne,
      Polynomial.natDegree_X_pow] at hd
    omega
  exact ⟨RZ, hR_monic, hR_deg, hR_eval0, hPZ_eq⟩

/-- **Claim 0 (Theorem F(c), rank-two families):** For any algebraically closed field `F` of
prime characteristic `p ≥ 3` and any `n ≥ 3` with `p ∤ n`, `n ∈ E3(F)`. -/
theorem inE3_of_not_dvd
    (F : Type) [Field F] [IsAlgClosed F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 3 ≤ p)
    (n : ℕ) (hn : 3 ≤ n) (hndvd : ¬ p ∣ n) :
    InE3 F n := by
  have hnF : (n : F) ≠ 0 := by
    intro hz
    exact hndvd ((CharP.cast_eq_zero_iff F p n).mp hz)
  by_cases hN : (Nval n : F) = 0
  · exact ⟨by omega, diffMatrix F n,
      ⟨diffMatrix_isToeplitz F n, diffMatrix_not_isInClass F hn hnF⟩,
      diffMatrix_cube_zero F n hN⟩
  · rcases exists_R_poly n hn with ⟨RZ, hRm, hRdeg, hR0, hcomp⟩
    let φ : ℤ →+* F := Int.castRingHom F
    let RF : F[X] := RZ.map φ
    have hRF_monic : RF.Monic := hRm.map φ
    have hRF_deg : RF.natDegree = 2 * n - 4 := by
      rw [hRm.natDegree_map φ, hRdeg]
    have hRF_deg_ne : RF.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hRF_monic.ne_zero, hRF_deg]
      intro hz
      have : 2 * n - 4 = 0 := by exact_mod_cast hz
      omega
    rcases IsAlgClosed.exists_root RF hRF_deg_ne with ⟨τ, hτ⟩
    have hτ_ne : τ ≠ 0 := by
      intro hz
      have h0 : RF.eval 0 = (Nval n : F) := by
        rw [Polynomial.eval_zero_map, hR0]
        rfl
      rw [Polynomial.IsRoot, hz, h0] at hτ
      exact hN hτ
    let ρ : F := τ + 1
    have hρ1 : ρ ≠ 1 := by
      intro h1
      apply hτ_ne
      linear_combination h1
    have hQρ : (∑ k : Fin n, ρ ^ k.1) ^ 2 = (n : F) ^ 2 * ρ ^ (n - 1) := by
      have hmap : ((∑ k ∈ Finset.range n, (Polynomial.X : ℤ[X]) ^ k) ^ 2 -
          Polynomial.C ((n : ℤ) ^ 2) * (Polynomial.X : ℤ[X]) ^ (n - 1)).comp
            (Polynomial.X + 1) = (Polynomial.X : ℤ[X]) ^ 2 * RZ := hcomp
      have hev := congr_arg (fun q : ℤ[X] => (q.map φ).eval τ) hmap
      simp only [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sum,
        Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
        Polynomial.map_C, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C] at hev
      have hRF0 : (RZ.map φ).eval τ = 0 := hτ
      rw [hRF0, mul_zero] at hev
      have hsum : (∑ k ∈ Finset.range n, (τ + 1) ^ k) = ∑ k : Fin n, ρ ^ k.1 := by
        rw [Fin.sum_univ_eq_sum_range]
      rw [hsum] at hev
      have hcast : φ ((n : ℤ) ^ 2) = (n : F) ^ 2 := by simp [φ]
      rw [hcast] at hev
      exact sub_eq_zero.mp hev
    have hρ0 : ρ ≠ 0 := by
      intro hz
      rw [hz] at hQρ
      have hsum0 : (∑ k : Fin n, (0 : F) ^ k.1) = 1 := by
        rcases n with _ | n'
        · omega
        rw [Fin.sum_univ_succ]
        simp
      have hpow0 : (0 : F) ^ (n - 1) = 0 := zero_pow (by omega)
      rw [hsum0, hpow0, mul_zero, one_pow] at hQρ
      exact one_ne_zero hQρ
    have hρn : ρ ^ n ≠ 1 := by
      intro h1
      have hgeom : (ρ - 1) * (∑ k : Fin n, ρ ^ k.1) = ρ ^ n - 1 := by
        rw [Fin.sum_univ_eq_sum_range]
        have := mul_geom_sum ρ n
        linear_combination this
      rw [h1, sub_self] at hgeom
      have hsum0 : (∑ k : Fin n, ρ ^ k.1) = 0 :=
        (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hρ1)
      rw [hsum0, zero_pow (by decide)] at hQρ
      exact mul_ne_zero (pow_ne_zero 2 hnF) (pow_ne_zero (n - 1) hρ0) hQρ.symm
    exact ⟨by omega, geomMatrix ρ n,
      ⟨geomMatrix_isToeplitz hρ0 n, geomMatrix_not_isInClass hρ0 hρ1 hn hρn⟩,
      geomMatrix_cube_zero hρ0 (by omega) hQρ⟩

/-- Helper: count of `k : Fin n` with `k.1 % m = t` when `n = (p - 1) * m + b`, `1 ≤ b < m`,
and `t < m`. -/
theorem card_filter_mod_eq {p m b t : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hb : b < m) (ht : t < m) :
    (Finset.univ.filter (fun k : Fin ((p - 1) * m + b) => k.1 % m = t)).card =
      if t < b then p else p - 1 := by
  split_ifs with htb
  · have hbij :
        (Finset.univ.filter (fun k : Fin ((p - 1) * m + b) => k.1 % m = t)).card =
          (Finset.univ : Finset (Fin p)).card := by
      symm
      refine Finset.card_bij
        (fun (q : Fin p) _ =>
          (⟨q.1 * m + t, by
            have hq : q.1 ≤ p - 1 := by omega
            nlinarith⟩ : Fin ((p - 1) * m + b)))
        (fun q _ => by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]⟩)
        (fun q₁ _ q₂ _ heq => by
          have hv : q₁.1 * m + t = q₂.1 * m + t := congr_arg Fin.val heq
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel hv)))
        (fun k hk => by
          rw [Finset.mem_filter] at hk
          have hqlt : k.1 / m < p := by
            have hdiv := Nat.div_add_mod k.1 m
            have hklt := k.2
            have hpm : (p - 1) * m + m = p * m := by
              have : (p - 1) + 1 = p := by omega
              nlinarith
            nlinarith
          refine ⟨⟨k.1 / m, hqlt⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp
          rw [← hk.2, mul_comm]; exact Nat.div_add_mod k.1 m)
    simpa using hbij
  · have hbij :
        (Finset.univ.filter (fun k : Fin ((p - 1) * m + b) => k.1 % m = t)).card =
          (Finset.univ : Finset (Fin (p - 1))).card := by
      symm
      refine Finset.card_bij
        (fun (q : Fin (p - 1)) _ =>
          (⟨q.1 * m + t, by
            have hq : q.1 + 1 ≤ p - 1 := q.2
            nlinarith⟩ : Fin ((p - 1) * m + b)))
        (fun q _ => by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]⟩)
        (fun q₁ _ q₂ _ heq => by
          have hv : q₁.1 * m + t = q₂.1 * m + t := congr_arg Fin.val heq
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel hv)))
        (fun k hk => by
          rw [Finset.mem_filter] at hk
          have hqlt : k.1 / m < p - 1 := by
            have hdiv := Nat.div_add_mod k.1 m
            have hklt := k.2
            by_contra hge
            have : p - 1 ≤ k.1 / m := by omega
            nlinarith
          refine ⟨⟨k.1 / m, hqlt⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp
          rw [← hk.2, mul_comm]; exact Nat.div_add_mod k.1 m)
    simpa using hbij

/-- Variant of `card_filter_mod_eq` for an arbitrary `n = (p - 1) * m + b`. -/
theorem card_filter_mod_eq_of_eq {n p m b t : ℕ} (hn_eq : n = (p - 1) * m + b)
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hb : b < m) (ht : t < m) :
    (Finset.univ.filter (fun k : Fin n => k.1 % m = t)).card =
      if t < b then p else p - 1 := by
  subst hn_eq
  exact card_filter_mod_eq hp hm hb ht

/-- **Claim 0 (Theorem G, comb family):** Over any field `F` of prime characteristic `p ≥ 3`,
if `n < p * m` and `2 * p * m ≤ 2 * n + m`, then `W(n, m)` is exotic with `W(n, m)^3 = 0`. -/
theorem combMatrix_exotic_cube_zero
    (F : Type) [Field F] (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 3 ≤ p)
    (n m : ℕ) (hlo : n < p * m) (hhi : 2 * p * m ≤ 2 * n + m) :
    IsExoticToeplitz (combMatrix F n m) ∧
    combMatrix F n m * combMatrix F n m * combMatrix F n m = 0 := by
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, mul_zero] at hlo
    omega
  have hpm_lt : (p - 1) * m < n := by
    have hmul : 2 * ((p - 1) * m) + 2 * m = 2 * p * m := by
      have : p = (p - 1) + 1 := by omega
      nlinarith
    omega
  set b : ℕ := n - (p - 1) * m
  have hn_eq : n = (p - 1) * m + b := by omega
  have hb1 : 1 ≤ b := by omega
  have hbm : b < m := by
    have : p * m = (p - 1) * m + m := by
      have : p = (p - 1) + 1 := by omega
      nlinarith
    omega
  have hm2b : m ≤ 2 * b := by
    have : 2 * p * m = 2 * ((p - 1) * m) + 2 * m := by
      have : p = (p - 1) + 1 := by omega
      nlinarith
    omega
  have hm2 : 2 ≤ m := by omega
  have hmn : m < n := by nlinarith
  have hT : IsToeplitz (combMatrix F n m) := by
    intro i₁ j₁ i₂ j₂ hij
    simp only [combMatrix]
    have hiff : Nat.ModEq m (i₁.1 + n) j₁.1 ↔ Nat.ModEq m (i₂.1 + n) j₂.1 := by
      constructor
      · intro h
        have h1 : Nat.ModEq m (i₁.1 + n + j₂.1) (j₁.1 + j₂.1) := h.add_right j₂.1
        have h2 : i₁.1 + n + j₂.1 = i₂.1 + n + j₁.1 := by omega
        rw [h2] at h1
        exact Nat.ModEq.add_right_cancel' j₁.1 (by simpa [Nat.add_comm] using h1)
      · intro h
        have h1 : Nat.ModEq m (i₂.1 + n + j₁.1) (j₂.1 + j₁.1) := h.add_right j₁.1
        have h2 : i₂.1 + n + j₁.1 = i₁.1 + n + j₂.1 := by omega
        rw [h2] at h1
        exact Nat.ModEq.add_right_cancel' j₂.1 (by simpa [Nat.add_comm] using h1)
    by_cases h : Nat.ModEq m (i₁.1 + n) j₁.1
    · simp [h, hiff.mp h]
    · have h' : ¬ Nat.ModEq m (i₂.1 + n) j₂.1 := fun h2 => h (hiff.mpr h2)
      simp [h, h']
  have hnc : ¬ IsInClass (combMatrix F n m) := by
    rcases n with _ | n'
    · omega
    rw [isInClass_iff_minors_zero (combMatrix F (n' + 1) m) hT]
    intro hmin
    set r : ℕ := m - b
    have hr1 : 1 ≤ r := by omega
    have hrm : r < m := by omega
    let k₁ : Fin n' := ⟨r - 1, by omega⟩
    let k₂ : Fin n' := ⟨m - 1, by omega⟩
    have hm_eq := hmin k₁ k₂
    simp only [combMatrix, k₁, k₂, Fin.val_succ, Fin.val_rev, Fin.val_zero] at hm_eq
    have h1 : Nat.ModEq m (r - 1 + 1 + (n' + 1)) 0 := by
      have heq : r - 1 + 1 + (n' + 1) = p * m := by
        have : p * m = (p - 1) * m + m := by
          have : p = (p - 1) + 1 := by omega
          nlinarith
        omega
      rw [heq]
      exact Nat.modEq_zero_iff_dvd.mpr ⟨p, mul_comm p m⟩
    have h2 : Nat.ModEq m (0 + (n' + 1)) (n' - (m - 1 + 1) + 1) := by
      have heq : 0 + (n' + 1) = (n' - (m - 1 + 1) + 1) + m := by omega
      rw [heq, Nat.ModEq, Nat.add_mod_right]
    have h3 : ¬ Nat.ModEq m (m - 1 + 1 + (n' + 1)) 0 := by
      intro hmod
      have hdvd : m ∣ (m - 1 + 1 + (n' + 1)) := Nat.modEq_zero_iff_dvd.mp hmod
      have heq : m - 1 + 1 + (n' + 1) = p * m + b := by
        have : p * m = (p - 1) * m + m := by
          have : p = (p - 1) + 1 := by omega
          nlinarith
        omega
      rw [heq] at hdvd
      have hbm_dvd : m ∣ b := (Nat.dvd_add_right ⟨p, mul_comm p m⟩).mp hdvd
      exact absurd (Nat.le_of_dvd (by omega) hbm_dvd) (by omega)
    have h4 : ¬ Nat.ModEq m (0 + (n' + 1)) (n' - (r - 1 + 1) + 1) := by
      intro hmod
      have heq : 0 + (n' + 1) = (n' - (r - 1 + 1) + 1) + r := by omega
      rw [heq] at hmod
      have hmod' : Nat.ModEq m ((n' - (r - 1 + 1) + 1) + r) ((n' - (r - 1 + 1) + 1) + 0) := by
        simpa [Nat.add_zero] using hmod
      have hr0 : Nat.ModEq m r 0 := Nat.ModEq.add_left_cancel' (n' - (r - 1 + 1) + 1) hmod'
      have hdvd : m ∣ r := Nat.modEq_zero_iff_dvd.mp hr0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    simp [h1, h3] at hm_eq
    exact hm_eq (by simpa using h2)
  have hcard : ∀ t : ℕ, t < m →
      ((Finset.univ.filter (fun k : Fin n => k.1 % m = t)).card : F) =
        if t < b then 0 else ((p - 1 : ℕ) : F) := by
    intro t ht
    have hcard_nat : (Finset.univ.filter (fun k : Fin n => k.1 % m = t)).card =
        if t < b then p else p - 1 :=
      card_filter_mod_eq_of_eq hn_eq (by omega) hm1 hbm ht
    rw [hcard_nat]
    split_ifs <;> simp [CharP.cast_eq_zero F p]
  have hW2 : ∀ i l : Fin n,
      (combMatrix F n m * combMatrix F n m) i l =
        if Nat.ModEq m (i.1 + 2 * n) l.1 then
          (if (i.1 + n) % m < b then 0 else ((p - 1 : ℕ) : F))
        else 0 := by
    intro i l
    simp only [Matrix.mul_apply, combMatrix]
    by_cases hmod : Nat.ModEq m (i.1 + 2 * n) l.1
    · simp only [hmod, ↓reduceIte]
      have hfilt :
          (∑ k : Fin n,
              (if Nat.ModEq m (i.1 + n) k.1 then (1 : F) else 0) *
              (if Nat.ModEq m (k.1 + n) l.1 then (1 : F) else 0)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 % m = (i.1 + n) % m), (1 : F) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k.1 % m = (i.1 + n) % m
        · have hk1 : Nat.ModEq m (i.1 + n) k.1 := hk.symm
          have hk2 : Nat.ModEq m (k.1 + n) l.1 := by
            have ha : Nat.ModEq m (i.1 + n + n) (k.1 + n) := hk1.add_right n
            have hb' : i.1 + n + n = i.1 + 2 * n := by omega
            rw [hb'] at ha
            exact ha.symm.trans hmod
          simp [hk, hk1, hk2]
        · have hk1 : ¬ Nat.ModEq m (i.1 + n) k.1 := fun h => hk h.symm
          simp [hk, hk1]
      rw [hfilt, Finset.sum_const, nsmul_one]
      exact hcard ((i.1 + n) % m) (Nat.mod_lt _ (by omega))
    · simp only [hmod, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk1 : Nat.ModEq m (i.1 + n) k.1
      · have hk2 : ¬ Nat.ModEq m (k.1 + n) l.1 := by
          intro h2
          have ha : Nat.ModEq m (i.1 + n + n) (k.1 + n) := hk1.add_right n
          have hb' : i.1 + n + n = i.1 + 2 * n := by omega
          rw [hb'] at ha
          exact hmod (ha.trans h2)
        simp [hk1, hk2]
      · simp [hk1]
  have hW3 : combMatrix F n m * combMatrix F n m * combMatrix F n m = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp_rw [hW2]
    set t₁ : ℕ := (i.1 + n) % m
    have ht₁ : t₁ < m := Nat.mod_lt _ (by omega)
    by_cases ht1b : t₁ < b
    · refine Finset.sum_eq_zero fun l _ => ?_
      simp [t₁, ht1b]
    · have ht2b : (i.1 + 2 * n) % m < b := by
        have hmod_n : n % m = b := by
          rw [hn_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbm]
        have hstep : (i.1 + 2 * n) % m = (t₁ + b) % m := by
          have : i.1 + 2 * n = (i.1 + n) + n := by omega
          rw [this, Nat.add_mod, hmod_n]
        rw [hstep]
        have hsub : t₁ + b = (t₁ + b - m) + m := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      by_cases hmod3 : Nat.ModEq m (i.1 + 3 * n) j.1
      · have hfilt :
            (∑ l : Fin n,
                (if Nat.ModEq m (i.1 + 2 * n) l.1 then
                    (if t₁ < b then (0 : F) else ((p - 1 : ℕ) : F)) else 0) *
                (combMatrix F n m l j)) =
            ((p - 1 : ℕ) : F) *
              (∑ l ∈ Finset.univ.filter (fun l : Fin n => l.1 % m = (i.1 + 2 * n) % m), (1 : F)) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [combMatrix, ht1b, ↓reduceIte]
          by_cases hl : l.1 % m = (i.1 + 2 * n) % m
          · have hl1 : Nat.ModEq m (i.1 + 2 * n) l.1 := hl.symm
            have hl2 : Nat.ModEq m (l.1 + n) j.1 := by
              have ha : Nat.ModEq m (i.1 + 2 * n + n) (l.1 + n) := hl1.add_right n
              have hb' : i.1 + 2 * n + n = i.1 + 3 * n := by omega
              rw [hb'] at ha
              exact ha.symm.trans hmod3
            simp [hl, hl1, hl2]
          · have hl1 : ¬ Nat.ModEq m (i.1 + 2 * n) l.1 := fun h => hl h.symm
            simp [hl, hl1]
        rw [hfilt, Finset.sum_const, nsmul_one,
          hcard ((i.1 + 2 * n) % m) (Nat.mod_lt _ (by omega))]
        simp [ht2b]
      · refine Finset.sum_eq_zero fun l _ => ?_
        simp only [combMatrix]
        by_cases hl1 : Nat.ModEq m (i.1 + 2 * n) l.1
        · have hl2 : ¬ Nat.ModEq m (l.1 + n) j.1 := by
            intro h2
            have ha : Nat.ModEq m (i.1 + 2 * n + n) (l.1 + n) := hl1.add_right n
            have hb' : i.1 + 2 * n + n = i.1 + 3 * n := by omega
            rw [hb'] at ha
            exact hmod3 (ha.trans h2)
          simp [hl1, hl2]
        · simp [hl1]
  exact ⟨⟨hT, hnc⟩, hW3⟩

/-- **Claim 0 (Theorem G, cofinite threshold):** Over any field `F` of prime characteristic `p ≥ 3`,
for every `n ≥ p * (2 * p - 1)` (written `2 * p * p ≤ n + p`), `W(n, ⌊n / p⌋ + 1)` is exotic
with cube zero, so `n ∈ E3(F)`. -/
theorem inE3_of_comb_ge
    (F : Type) [Field F] (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 3 ≤ p)
    (n : ℕ) (hn : 2 * p * p ≤ n + p) :
    IsExoticToeplitz (combMatrix F n (n / p + 1)) ∧
    combMatrix F n (n / p + 1) * combMatrix F n (n / p + 1) * combMatrix F n (n / p + 1) = 0 ∧
    InE3 F n := by
  have hp0 : 0 < p := by omega
  have hdiv := Nat.div_add_mod n p
  have hmod := Nat.mod_lt n hp0
  have hlo : n < p * (n / p + 1) := by nlinarith
  have hhi : 2 * p * (n / p + 1) ≤ 2 * n + (n / p + 1) := by
    have hq : p * (2 * p - 1) ≤ n := by
      have : p * (2 * p - 1) + p = 2 * p * p := by
        have : 2 * p = (2 * p - 1) + 1 := by omega
        nlinarith
      omega
    have hq2 : 2 * p - 1 ≤ n / p := by
      have h1 : p * (2 * p - 1) ≤ p * (n / p) + n % p := by linarith
      nlinarith
    have hmul : (2 * p - 1) * (n / p + 1) ≤ 2 * n := by
      have h1 : 2 * p * (n / p) ≤ 2 * n := by
        have hassoc : 2 * p * (n / p) = 2 * (p * (n / p)) := by ring
        omega
      have hsub : (2 * p - 1) * (n / p + 1) + n / p = 2 * p * (n / p) + (2 * p - 1) := by
        have : (2 * p - 1) + 1 = 2 * p := by omega
        nlinarith
      omega
    have hexp : (2 * p - 1) * (n / p + 1) + (n / p + 1) = 2 * p * (n / p + 1) := by
      have : 2 * p = (2 * p - 1) + 1 := by omega
      nlinarith
    omega
  rcases combMatrix_exotic_cube_zero F p hp n (n / p + 1) hlo hhi with ⟨hex, h3⟩
  exact ⟨hex, h3, ⟨by nlinarith, combMatrix F n (n / p + 1), hex, h3⟩⟩

end ToeplitzCubeZeroE3
