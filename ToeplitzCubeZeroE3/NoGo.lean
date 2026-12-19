/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ToeplitzCubeZeroE3.Apolar
public import ToeplitzCubeZeroE3.Basic
public import ToeplitzCubeZeroE3.Defs

/-!
# Non-existence: `p`, `2p` and `9` (`ToeplitzCubeZeroE3.NoGo`)

Translates a Toeplitz matrix into the linear functional studied in `ToeplitzCubeZeroE3.Apolar`
and deduces
- `not_inE3_prime` (Claim 1, Theorem P: `p ∉ E3(F)` in characteristic `p`);
- `not_inE3_two_mul_prime` (Claim 2, Theorem S: `2p ∉ E3(F)` for `p ≥ 3`);
- `not_inE3_nine_char_three` (Claim 4, Theorem Q(a): `9 ∉ E3(F)` for `p = 3`).
-/

@[expose] public section

namespace ToeplitzCubeZeroE3

open Polynomial Matrix

variable {F : Type} [Field F]

/-! ### From Toeplitz matrices to functionals -/

/-- The diagonal values of `T`, listed from the top right corner (`a = 0`) to the bottom left
corner (`a = 2n - 2`). -/
def toeplitzSymbol {n : ℕ} (T : Matrix (Fin n) (Fin n) F) (a : ℕ) : F :=
  if h : a < n then T ⟨0, by omega⟩ ⟨n - 1 - a, by omega⟩
  else if h2 : a - (n - 1) < n then T ⟨a - (n - 1), h2⟩ ⟨0, by omega⟩ else 0

theorem toeplitzSymbol_eq {n : ℕ} {T : Matrix (Fin n) (Fin n) F} (hT : IsToeplitz T)
    (i j : Fin n) : toeplitzSymbol T (i.1 + (n - 1 - j.1)) = T i j := by
  have hi := i.2
  have hj := j.2
  unfold toeplitzSymbol
  split_ifs with h1 h2
  · apply hT
    simp only
    omega
  · apply hT
    simp only
    omega
  · exfalso
    omega

/-- The functional `X^a ↦ toeplitzSymbol T a`, zero in degrees `≥ 2n - 1`. -/
noncomputable def toeplitzFunctional {n : ℕ} (T : Matrix (Fin n) (Fin n) F) : F[X] →ₗ[F] F :=
  ∑ a ∈ Finset.range (2 * n - 1), toeplitzSymbol T a • lcoeff F a

theorem toeplitzFunctional_X_pow {n : ℕ} (T : Matrix (Fin n) (Fin n) F) {a : ℕ}
    (ha : a < 2 * n - 1) : toeplitzFunctional T (X ^ a) = toeplitzSymbol T a := by
  simp [toeplitzFunctional, LinearMap.sum_apply, coeff_X_pow, ha]

/-- The polynomial of degree `< n` attached to a column vector. -/
noncomputable def columnPoly {n : ℕ} (v : Fin n → F) : F[X] :=
  ∑ j : Fin n, C (v j) * X ^ (n - 1 - j.1)

theorem coeff_columnPoly {n : ℕ} (v : Fin n → F) (m : ℕ) :
    (columnPoly v).coeff m = if h : m < n then v ⟨n - 1 - m, by omega⟩ else 0 := by
  rw [columnPoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n - 1 - m, by omega⟩]
    · rw [ite_eq_left]
      simp only
      omega
    · intro j _ hj
      have hj2 := j.2
      rw [ite_eq_right]
      intro hm
      apply hj
      apply Fin.ext
      simp only
      omega
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have hj2 := j.2
    rw [ite_eq_right (by omega)]

theorem catMap_columnPoly {n : ℕ} {T : Matrix (Fin n) (Fin n) F} (hT : IsToeplitz T)
    (v : Fin n → F) :
    catMap n (toeplitzFunctional T) (columnPoly v) = columnPoly (T *ᵥ v) := by
  ext m
  rw [coeff_catMap, coeff_columnPoly]
  split_ifs with h
  · rw [columnPoly, Finset.mul_sum, map_sum, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    have hj := j.2
    have hmul : (X : F[X]) ^ (n - 1 - m) * (C (v j) * X ^ (n - 1 - j.1)) =
        v j • X ^ ((n - 1 - m) + (n - 1 - j.1)) := by
      rw [smul_eq_C_mul, pow_add]
      ring
    rw [hmul, map_smul, toeplitzFunctional_X_pow T (by omega), smul_eq_mul, mul_comm]
    exact congrArg (· * v j) (toeplitzSymbol_eq hT ⟨n - 1 - m, by omega⟩ j)
  · rfl

theorem exists_columnPoly {n : ℕ} {f : F[X]} (hf : f ∈ degreeLT F n) :
    ∃ v : Fin n → F, columnPoly v = f := by
  refine ⟨fun j => f.coeff (n - 1 - j.1), ?_⟩
  ext m
  rw [coeff_columnPoly]
  split_ifs with h
  · simp only
    congr 1
    omega
  · rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hf
    exact (hf m (by omega)).symm

/-- A cube-zero Toeplitz matrix of size `n` with `n = 0` in `F` lies in one of the three classes,
provided `X^n + κ` splits in powers and the Wronskian constraint holds. -/
theorem isInClass_of_core {n : ℕ} (hn : 1 ≤ n) (hn0 : (n : F) = 0)
    (T : Matrix (Fin n) (Fin n) F) (hT : IsToeplitz T) (h3 : T * T * T = 0)
    (hsplit : SplitsInPowers F n) (hrig : WronskianRigid F n) : IsInClass T := by
  have hcub : ∀ f ∈ degreeLT F n, catMap n (toeplitzFunctional T)
      (catMap n (toeplitzFunctional T) (catMap n (toeplitzFunctional T) f)) = 0 := by
    intro f hf
    obtain ⟨v, rfl⟩ := exists_columnPoly hf
    rw [catMap_columnPoly hT, catMap_columnPoly hT, catMap_columnPoly hT, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, h3, Matrix.zero_mulVec]
    simp [columnPoly]
  have hent : ∀ i j : Fin n, T i j = toeplitzFunctional T (X ^ (i.1 + (n - 1 - j.1))) := by
    intro i j
    have hi := i.2
    have hj := j.2
    rw [toeplitzFunctional_X_pow T (by omega), toeplitzSymbol_eq hT]
  rcases core_dichotomy hn hn0 _ hcub hsplit hrig with h0 | ⟨κ, hκ⟩
  · right
    left
    intro i j hij
    have hj := j.2
    rw [hent, h0 _ (mem_degreeLT_of_natDegree_lt (by rw [natDegree_X_pow]; omega))]
  · have hshift : ∀ a, a < n - 1 →
        toeplitzFunctional T (X ^ (a + n)) = -κ * toeplitzFunctional T (X ^ a) := by
      intro a ha
      have h1 := hκ (X ^ a) (mem_degreeLT_of_natDegree_lt (by rwa [natDegree_X_pow]))
      rw [add_mul, ← pow_add, ← smul_eq_C_mul, map_add, map_smul, smul_eq_mul, add_comm n a] at h1
      linear_combination h1
    rcases eq_or_ne κ 0 with rfl | hκ0
    · left
      intro i j hij
      have hi := i.2
      rw [hent, show i.1 + (n - 1 - j.1) = (i.1 - 1 - j.1) + n by omega, hshift _ (by omega)]
      ring
    · right
      right
      refine ⟨-κ⁻¹, fun i j i' j' h => ?_⟩
      have hi' := i'.2
      have hj := j.2
      have hj' := j'.2
      rw [hent i j, hent i' j', show i'.1 + (n - 1 - j'.1) = (i.1 + (n - 1 - j.1)) + n by omega,
        hshift _ (by omega)]
      field_simp

/-! ### Descent from the algebraic closure -/

/-- Membership in the three classes descends along a field extension. -/
theorem isInClass_of_map {K : Type} [Field K] (φ : F →+* K) {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin n) (Fin n) F) (hT : IsToeplitz T) (h : IsInClass (T.map φ)) :
    IsInClass T := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hTφ : IsToeplitz (T.map φ) := fun i₁ j₁ i₂ j₂ hij => congrArg φ (hT i₁ j₁ i₂ j₂ hij)
  rw [isInClass_iff_minors_zero T hT]
  intro k₁ k₂
  have h1 := (isInClass_iff_minors_zero (T.map φ) hTφ).1 h k₁ k₂
  simp only [Matrix.map_apply, ← map_mul] at h1
  exact φ.injective h1

/-- Non-existence over `F` follows from the two polynomial conditions over the closure. -/
theorem not_inE3_of_closure {n : ℕ} (hn0 : (n : AlgebraicClosure F) = 0)
    (hsplit : SplitsInPowers (AlgebraicClosure F) n)
    (hrig : WronskianRigid (AlgebraicClosure F) n) : ¬ InE3 F n := by
  rintro ⟨hn, T, ⟨hT, hnc⟩, h3⟩
  apply hnc
  refine isInClass_of_map (algebraMap F (AlgebraicClosure F)) hn T hT
    (isInClass_of_core hn hn0 _ (fun i₁ j₁ i₂ j₂ hij =>
      congrArg (algebraMap F (AlgebraicClosure F)) (hT i₁ j₁ i₂ j₂ hij)) ?_ hsplit hrig)
  rw [← Matrix.map_mul, ← Matrix.map_mul, h3]
  ext i j
  simp

theorem splitsInPowers_prime_pow (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (j : ℕ) : SplitsInPowers K (p ^ j) := by
  intro κ
  left
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (-κ) (pow_pos (Fact.out : p.Prime).pos j)
  refine ⟨ρ, ?_⟩
  rw [sub_pow_char_pow, ← C_pow, hρ, C_neg, sub_neg_eq_add]

theorem splitsInPowers_two_mul_prime (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (hp : 3 ≤ p) : SplitsInPowers K (2 * p) := by
  intro κ
  rcases eq_or_ne κ 0 with rfl | hκ
  · left
    exact ⟨0, by simp⟩
  right
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (-κ) (by omega : 0 < 2 * p)
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hρ
    exact hκ (by linear_combination hρ)
  refine ⟨p, ρ, -ρ, rfl, fun h => ?_, ?_⟩
  · exact mul_ne_zero h2 hρ0 (by linear_combination h)
  · rw [← mul_pow, show (X - C ρ) * (X - C (-ρ)) = X ^ 2 - C (ρ ^ 2) by rw [C_neg, C_pow]; ring,
      sub_pow_char, ← pow_mul, ← C_pow, ← pow_mul, hρ, C_neg, sub_neg_eq_add]

/-! ### The three excluded sizes -/

/-- **Claim 1 (Theorem P):** over every field of prime characteristic `p`, `p ∉ E3(F)`. -/
theorem not_inE3_prime (F : Type) [Field F] (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] :
    ¬ InE3 F p := by
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap
    (algebraMap F (AlgebraicClosure F)).injective p
  refine not_inE3_of_closure (CharP.cast_eq_zero _ p) ?_
    (wronskianRigid_of_le_two_mul (p := p) (Fact.out : p.Prime).one_le (by omega))
  simpa using splitsInPowers_prime_pow (AlgebraicClosure F) p 1

/-- **Claim 2 (Theorem S):** over every field of prime characteristic `p ≥ 3`, `2p ∉ E3(F)`. -/
theorem not_inE3_two_mul_prime (F : Type) [Field F] (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hp : 3 ≤ p) : ¬ InE3 F (2 * p) := by
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap
    (algebraMap F (AlgebraicClosure F)).injective p
  refine not_inE3_of_closure ?_ (splitsInPowers_two_mul_prime _ p hp)
    (wronskianRigid_of_le_two_mul (p := p) (Fact.out : p.Prime).one_le le_rfl)
  rw [Nat.cast_mul, CharP.cast_eq_zero _ p, mul_zero]

/-- **Claim 4 (Theorem Q(a)):** over every field of characteristic `3`, `9 ∉ E3(F)`. -/
theorem not_inE3_nine_char_three (F : Type) [Field F] [CharP F 3] : ¬ InE3 F 9 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : CharP (AlgebraicClosure F) 3 := charP_of_injective_algebraMap
    (algebraMap F (AlgebraicClosure F)).injective 3
  refine not_inE3_of_closure ?_ ?_ wronskianRigid_nine
  · exact (CharP.cast_eq_zero_iff (AlgebraicClosure F) 3 9).2 (by decide)
  · exact splitsInPowers_prime_pow (AlgebraicClosure F) 3 2

end ToeplitzCubeZeroE3
