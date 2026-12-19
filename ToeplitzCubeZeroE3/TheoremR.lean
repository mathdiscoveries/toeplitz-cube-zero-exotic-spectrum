/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ToeplitzCubeZeroE3.Basic
public import ToeplitzCubeZeroE3.Defs
public import ToeplitzCubeZeroE3.Families

/-!
# Theorem R: Explicit Exotic Cube-Zero Family at `n = p ^ k` (`ToeplitzCubeZeroE3.TheoremR`)

Proves Claim 3 (`theorem_R` and `inE3_prime_pow_mul`): for every prime `p ≥ 5` and integer `k ≥ 2`,
the `p^k × p^k` Toeplitz matrix `theoremRMatrix p k` over `ZMod p` is exotic and satisfies
`T * T * T = 0`, and pushes the witness forward via `ZMod.castHom` and `inE3_mul` to give
`m * p ^ k ∈ E3(F)` over any field `F` of characteristic `p`.
-/

@[expose] public section

namespace ToeplitzCubeZeroE3

open Matrix

/-- Power sum over all elements of `ZMod p` for positive exponent `m ≥ 1`. -/
theorem zmod_sum_pow {p : ℕ} [Fact (Nat.Prime p)] {m : ℕ} (hm : 1 ≤ m) :
    (∑ x : ZMod p, x ^ m) = if p - 1 ∣ m then -1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun u => (u : ZMod p), Units.val_injective⟩
  have hmap : Finset.univ.map φ = Finset.univ \ {(0 : ZMod p)} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, φ]
    exact isUnit_iff_ne_zero
  calc (∑ x : ZMod p, x ^ m)
      = ∑ x ∈ Finset.univ \ {(0 : ZMod p)}, x ^ m := by
          rw [← Finset.sum_sdiff ({(0 : ZMod p)} : Finset (ZMod p)).subset_univ,
            Finset.sum_singleton, zero_pow hm0, add_zero]
    _ = ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ m) := by
          rw [← hmap, Finset.sum_map]; rfl
    _ = if p - 1 ∣ m then -1 else 0 := by
          have h := FiniteField.sum_pow_units (ZMod p) m
          simpa [ZMod.card p] using h

/-- For prime `p ≥ 5`, `∑ x : ZMod p, x⁻¹ = 0`. -/
theorem zmod_sum_inv {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) :
    (∑ x : ZMod p, x⁻¹) = 0 := by
  have heq : ∀ x : ZMod p, x⁻¹ = x ^ (p - 2) := by
    intro x
    by_cases hx : x = 0
    · simp [hx, zero_pow (by omega : p - 2 ≠ 0)]
    · have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
      have hmul : x * x ^ (p - 2) = 1 := by
        rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega, hflt]
      exact inv_eq_of_mul_eq_one_right hmul
  simp_rw [heq]
  rw [zmod_sum_pow (by omega : 1 ≤ p - 2)]
  have hnd : ¬ (p - 1 ∣ p - 2) := by
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  simp [hnd]

/-- For prime `p ≥ 5`, `∑ x : ZMod p, (x⁻¹)^2 = 0`. -/
theorem zmod_sum_inv_sq {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) :
    (∑ x : ZMod p, (x⁻¹) ^ 2) = 0 := by
  have heq : ∀ x : ZMod p, (x⁻¹) ^ 2 = x ^ (p - 3) := by
    intro x
    by_cases hx : x = 0
    · simp [hx, zero_pow (by omega : p - 3 ≠ 0)]
    · have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
      have hmul : x ^ 2 * x ^ (p - 3) = 1 := by
        rw [← pow_add, show 2 + (p - 3) = p - 1 by omega, hflt]
      have hinv : (x ^ 2)⁻¹ = x ^ (p - 3) := inv_eq_of_mul_eq_one_right hmul
      rw [inv_pow, hinv]
  simp_rw [heq]
  rw [zmod_sum_pow (by omega : 1 ≤ p - 3)]
  have hnd : ¬ (p - 1 ∣ p - 3) := by
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  simp [hnd]

/-- Convolution-type matrices `M s t = f (t - s)` over `ZMod p` commute pairwise. -/
theorem diff_kernel_mul_comm {p : ℕ} [Fact (Nat.Prime p)]
    (f g : ZMod p → ZMod p) :
    (Matrix.of fun s t : ZMod p => f (t - s)) * (Matrix.of fun s t : ZMod p => g (t - s)) =
    (Matrix.of fun s t : ZMod p => g (t - s)) * (Matrix.of fun s t : ZMod p => f (t - s)) := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.of_apply]
  let e : ZMod p ≃ ZMod p := Equiv.subLeft (s + t)
  refine Fintype.sum_equiv e _ _ fun r => ?_
  simp only [e, Equiv.subLeft_apply]
  have h1 : r - s = t - (s + t - r) := by ring
  have h2 : t - r = (s + t - r) - s := by ring
  rw [h1, h2, mul_comm]

theorem theoremRMatrix_isToeplitz (p k : ℕ) : IsToeplitz (theoremRMatrix p k) := by
  intro i₁ j₁ i₂ j₂ hij
  simp only [theoremRMatrix]
  have hd : (i₁.1 : ℤ) - (j₁.1 : ℤ) = (i₂.1 : ℤ) - (j₂.1 : ℤ) := by omega
  rw [hd]

/-- Helper: `p ^ k ≡ 1 (mod p - 1)` in `ℤ`. -/
theorem prime_pow_sub_one_dvd (p k : ℕ) : ((p : ℤ) - 1) ∣ ((p ^ k : ℕ) : ℤ) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q * (p : ℤ) + 1, ?_⟩
    push_cast at hq
    push_cast [pow_succ]
    linear_combination (p : ℤ) * hq

theorem theoremRMatrix_not_isInClass {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsInClass (theoremRMatrix p k) := by
  set n : ℕ := p ^ k
  have hn_ge : p * p ≤ n := by
    calc p * p = p ^ 2 := by ring
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have h2p_lt : 2 * p < n := by nlinarith
  have hn1 : 1 ≤ n := by omega
  have hcast : n = (n - 1) + 1 := by omega
  have hp_dvd_n : p ∣ n := dvd_pow_self p (by omega : k ≠ 0)
  have hn_zmod : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hp_dvd_n
  have hpm1_dvd : ((p : ℤ) - 1) ∣ ((n : ℤ) - 1) := prime_pow_sub_one_dvd p k
  rintro (hu | hl | ⟨θ, hθ⟩)
  · -- Upper triangular contradicts T(p, 0) = 1
    have hval := hu ⟨p, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega)
    simp only [theoremRMatrix, theoremRSymbol, Nat.cast_zero, sub_zero] at hval
    have hcond : ((p : ℤ) - 1) ∣ ((p : ℤ) - 1) ∧ (p : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ) :=
      ⟨dvd_refl _, by omega⟩
    rw [if_pos hcond] at hval
    have h1 : ((1 - (p : ℤ) : ℤ) : ZMod p) = 1 := by simp
    rw [h1] at hval
    exact one_ne_zero hval
  · -- Lower triangular contradicts T(0, n - 2p) = 1
    have hval := hl ⟨0, by omega⟩ ⟨n - 2 * p, by omega⟩ (by dsimp; omega)
    simp only [theoremRMatrix, theoremRSymbol, Nat.cast_zero, zero_sub] at hval
    have hsub : -((n - 2 * p : ℕ) : ℤ) = (2 * (p : ℤ) - (n : ℤ)) := by omega
    rw [hsub] at hval
    have hdvd : ((p : ℤ) - 1) ∣ (2 * (p : ℤ) - (n : ℤ) - 1) := by
      have hsplit : 2 * (p : ℤ) - (n : ℤ) - 1 = 2 * ((p : ℤ) - 1) - ((n : ℤ) - 1) := by ring
      rw [hsplit]
      exact dvd_sub (dvd_mul_left _ 2) hpm1_dvd
    have hne : 2 * (p : ℤ) - (n : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ) := by omega
    have hcond : ((p : ℤ) - 1) ∣ (2 * (p : ℤ) - (n : ℤ) - 1) ∧
        2 * (p : ℤ) - (n : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ) := ⟨hdvd, hne⟩
    rw [if_pos hcond] at hval
    have h1 : ((1 - (2 * (p : ℤ) - (n : ℤ)) : ℤ) : ZMod p) = 1 := by
      push_cast
      rw [ZMod.natCast_self, hn_zmod]
      ring
    rw [h1] at hval
    exact one_ne_zero hval
  · -- θ-circulant contradicts column d = p (α_p = 1, β_p = 0) and d = 2p (α_{2p} = 0, β_{2p} = 1)
    have h_p := hθ ⟨0, by omega⟩ ⟨n - p, by omega⟩ ⟨p, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega)
    have h_2p := hθ ⟨0, by omega⟩ ⟨n - 2 * p, by omega⟩ ⟨2 * p, by omega⟩ ⟨0, by omega⟩
      (by dsimp; omega)
    have hαp : theoremRMatrix p k ⟨p, by omega⟩ ⟨0, by omega⟩ = 1 := by
      simp only [theoremRMatrix, theoremRSymbol, Nat.cast_zero, sub_zero]
      have hcond : ((p : ℤ) - 1) ∣ ((p : ℤ) - 1) ∧ (p : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ) :=
        ⟨dvd_refl _, by omega⟩
      rw [if_pos hcond]
      simp
    have hβp : theoremRMatrix p k ⟨0, by omega⟩ ⟨n - p, by omega⟩ = 0 := by
      simp only [theoremRMatrix, theoremRSymbol, Nat.cast_zero, zero_sub]
      have hnc : ¬ (((p : ℤ) - 1) ∣ (-((n - p : ℕ) : ℤ) - 1) ∧
          -((n - p : ℕ) : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ)) := by
        rintro ⟨hdvd, _⟩
        have hsub : -((n - p : ℕ) : ℤ) - 1 = ((p : ℤ) - 1) - ((n : ℤ) - 1) - 1 := by omega
        rw [hsub] at hdvd
        have hdvd1 : ((p : ℤ) - 1) ∣ (1 : ℤ) := by
          have h1 := dvd_sub (dvd_sub (dvd_refl ((p : ℤ) - 1)) hpm1_dvd) hdvd
          simpa using h1
        have hle := Int.le_of_dvd (by decide) hdvd1
        omega
      simp only [hnc, ↓reduceIte]
    have hα2p : theoremRMatrix p k ⟨2 * p, by omega⟩ ⟨0, by omega⟩ = 0 := by
      simp only [theoremRMatrix, theoremRSymbol, Nat.cast_zero, sub_zero]
      have hnc : ¬ (((p : ℤ) - 1) ∣ (((2 * p : ℕ) : ℤ) - 1) ∧
          ((2 * p : ℕ) : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ)) := by
        rintro ⟨hdvd, _⟩
        have hsplit : ((2 * p : ℕ) : ℤ) - 1 = 2 * ((p : ℤ) - 1) + 1 := by push_cast; ring
        rw [hsplit] at hdvd
        have hdvd1 : ((p : ℤ) - 1) ∣ (1 : ℤ) := (dvd_add_right (dvd_mul_left _ 2)).mp hdvd
        have hle := Int.le_of_dvd (by decide) hdvd1
        omega
      simp only [hnc, ↓reduceIte]
    have hβ2p : theoremRMatrix p k ⟨0, by omega⟩ ⟨n - 2 * p, by omega⟩ = 1 := by
      simp only [theoremRMatrix, theoremRSymbol, Nat.cast_zero, zero_sub]
      have hsub : -((n - 2 * p : ℕ) : ℤ) = 2 * (p : ℤ) - (n : ℤ) := by omega
      rw [hsub]
      have hdvd : ((p : ℤ) - 1) ∣ (2 * (p : ℤ) - (n : ℤ) - 1) := by
        have hsplit : 2 * (p : ℤ) - (n : ℤ) - 1 = 2 * ((p : ℤ) - 1) - ((n : ℤ) - 1) := by ring
        rw [hsplit]
        exact dvd_sub (dvd_mul_left _ 2) hpm1_dvd
      have hcond : ((p : ℤ) - 1) ∣ (2 * (p : ℤ) - (n : ℤ) - 1) ∧
          2 * (p : ℤ) - (n : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ) := ⟨hdvd, by omega⟩
      rw [if_pos hcond]
      push_cast
      rw [ZMod.natCast_self, hn_zmod]
      ring
    rw [hβ2p, hα2p, mul_zero] at h_2p
    exact one_ne_zero h_2p

theorem theoremRMatrix_cube_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    {k : ℕ} (hk : 2 ≤ k) :
    theoremRMatrix p k * theoremRMatrix p k * theoremRMatrix p k = 0 := by
  set n : ℕ := p ^ k
  have hn_ge : p * p ≤ n := by
    calc p * p = p ^ 2 := by ring
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have hn3 : 3 ≤ n := by nlinarith
  have hp_dvd_n : p ∣ n := dvd_pow_self p (by omega : k ≠ 0)
  have hn_zmod : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hp_dvd_n
  have hpm1_dvd : ((p : ℤ) - 1) ∣ ((n : ℤ) - 1) := prime_pow_sub_one_dvd p k
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h6_ne : (6 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h
    have hp_prime : Nat.Prime p := Fact.out
    have hle := Nat.le_of_dvd (by decide) hd
    have h56 : p = 5 ∨ p = 6 := by omega
    rcases h56 with rfl | rfl
    · exact absurd hd (by decide)
    · exact absurd hp_prime (by decide)
  let U : Matrix (Fin n) (ZMod p) (ZMod p) := fun i s => s ^ i.1
  let V : Matrix (Fin n) (ZMod p) (ZMod p) := fun i s => (i.1 : ZMod p) * s ^ (i.1 - 1)
  let U' : Matrix (ZMod p) (Fin n) (ZMod p) := fun s j => s ^ (n - 1 - j.1)
  let V' : Matrix (ZMod p) (Fin n) (ZMod p) :=
    fun s j => ((n - 1 - j.1 : ℕ) : ZMod p) * s ^ (n - 1 - j.1 - 1)
  let revE : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev_val : ∀ i : Fin n, (revE i).1 = n - 1 - i.1 := fun i => by
    change i.rev.1 = n - 1 - i.1
    rw [Fin.val_rev]
    omega
  -- Step 1: Factorization T = U * V' + V * U'
  have hfac : theoremRMatrix p k = U * V' + V * U' := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    dsimp only [U, V, U', V']
    set a : ℕ := i.1 + (n - 1 - j.1)
    have ha_eq : (a : ℤ) = ((i.1 : ℤ) - (j.1 : ℤ)) + (n : ℤ) - 1 := by omega
    by_cases ha0 : a = 0
    · have hi0 : i.1 = 0 := by omega
      have hj0 : n - 1 - j.1 = 0 := by omega
      have hrhs : (∑ s : ZMod p,
          (s ^ i.1 * (((n - 1 - j.1 : ℕ) : ZMod p) * s ^ (n - 1 - j.1 - 1)) +
            (i.1 : ZMod p) * s ^ (i.1 - 1) * s ^ (n - 1 - j.1))) = 0 := by
        simp [hi0, hj0]
      rw [hrhs]
      simp only [theoremRMatrix, theoremRSymbol]
      have hnc : ¬ (((p : ℤ) - 1) ∣ ((i.1 : ℤ) - (j.1 : ℤ) - 1) ∧
          (i.1 : ℤ) - (j.1 : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ)) := by
        rintro ⟨hdvd, _⟩
        have hd1 : (i.1 : ℤ) - (j.1 : ℤ) - 1 = -(n : ℤ) := by omega
        rw [hd1] at hdvd
        have hdvd1 : ((p : ℤ) - 1) ∣ (1 : ℤ) := by
          have hsum := dvd_add hpm1_dvd hdvd
          have hneg1 : ((n : ℤ) - 1) + -(n : ℤ) = -1 := by ring
          rw [hneg1] at hsum
          exact dvd_neg.mp hsum
        have hle := Int.le_of_dvd (by decide) hdvd1
        omega
      simp only [hnc, ↓reduceIte]
    · by_cases ha1 : a = 1
      · have hrhs : (∑ s : ZMod p,
            (s ^ i.1 * (((n - 1 - j.1 : ℕ) : ZMod p) * s ^ (n - 1 - j.1 - 1)) +
              (i.1 : ZMod p) * s ^ (i.1 - 1) * s ^ (n - 1 - j.1))) = 0 := by
          have hterm : ∀ s : ZMod p,
              s ^ i.1 * (((n - 1 - j.1 : ℕ) : ZMod p) * s ^ (n - 1 - j.1 - 1)) +
                (i.1 : ZMod p) * s ^ (i.1 - 1) * s ^ (n - 1 - j.1) = 1 := by
            intro s
            have hcases : (i.1 = 0 ∧ n - 1 - j.1 = 1) ∨ (i.1 = 1 ∧ n - 1 - j.1 = 0) := by omega
            rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> simp [hi, hj]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_one,
            ZMod.natCast_self]
        rw [hrhs]
        simp only [theoremRMatrix, theoremRSymbol]
        have hnc : ¬ (((p : ℤ) - 1) ∣ ((i.1 : ℤ) - (j.1 : ℤ) - 1) ∧
            (i.1 : ℤ) - (j.1 : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ)) := by
          rintro ⟨_, hne⟩
          exact hne (by omega)
        simp only [hnc, ↓reduceIte]
      · have ha2 : 2 ≤ a := by omega
        have hterm : ∀ s : ZMod p,
            s ^ i.1 * (((n - 1 - j.1 : ℕ) : ZMod p) * s ^ (n - 1 - j.1 - 1)) +
              (i.1 : ZMod p) * s ^ (i.1 - 1) * s ^ (n - 1 - j.1) =
              (a : ZMod p) * s ^ (a - 1) := by
          intro s
          by_cases hi0 : i.1 = 0
          · have hja : n - 1 - j.1 = a := by omega
            simp [hi0, hja]
          · by_cases hj0 : n - 1 - j.1 = 0
            · have hia : i.1 = a := by omega
              simp [hj0, hia]
            · have h1 : s ^ i.1 * s ^ (n - 1 - j.1 - 1) = s ^ (a - 1) := by
                rw [← pow_add]; congr 1; omega
              have h2 : s ^ (i.1 - 1) * s ^ (n - 1 - j.1) = s ^ (a - 1) := by
                rw [← pow_add]; congr 1; omega
              have hcast : (a : ZMod p) = (i.1 : ZMod p) + ((n - 1 - j.1 : ℕ) : ZMod p) := by
                dsimp only [a]; push_cast; rfl
              rw [hcast]
              calc s ^ i.1 * (((n - 1 - j.1 : ℕ) : ZMod p) * s ^ (n - 1 - j.1 - 1)) +
                    (i.1 : ZMod p) * s ^ (i.1 - 1) * s ^ (n - 1 - j.1)
                  = ((n - 1 - j.1 : ℕ) : ZMod p) * (s ^ i.1 * s ^ (n - 1 - j.1 - 1)) +
                      (i.1 : ZMod p) * (s ^ (i.1 - 1) * s ^ (n - 1 - j.1)) := by ring
                _ = ((n - 1 - j.1 : ℕ) : ZMod p) * s ^ (a - 1) +
                      (i.1 : ZMod p) * s ^ (a - 1) := by rw [h1, h2]
                _ = ((i.1 : ZMod p) + ((n - 1 - j.1 : ℕ) : ZMod p)) * s ^ (a - 1) := by ring
        simp_rw [hterm, ← Finset.mul_sum, zmod_sum_pow (by omega : 1 ≤ a - 1)]
        simp only [theoremRMatrix, theoremRSymbol]
        have hne2 : (i.1 : ℤ) - (j.1 : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ) := by omega
        have hdvd_iff : ((p : ℤ) - 1) ∣ ((i.1 : ℤ) - (j.1 : ℤ) - 1) ↔ p - 1 ∣ a - 1 := by
          have hrel : ((a - 1 : ℕ) : ℤ) = ((i.1 : ℤ) - (j.1 : ℤ) - 1) + ((n : ℤ) - 1) := by omega
          have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          rw [← Int.ofNat_dvd, hpm1, hrel]
          exact ⟨fun h => dvd_add h hpm1_dvd, fun h => by
            have := dvd_sub h hpm1_dvd; simpa using this⟩
        by_cases hdiv : p - 1 ∣ a - 1
        · have hcond : ((p : ℤ) - 1) ∣ ((i.1 : ℤ) - (j.1 : ℤ) - 1) ∧
              (i.1 : ℤ) - (j.1 : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ) := ⟨hdvd_iff.mpr hdiv, hne2⟩
          rw [if_pos hcond, if_pos hdiv, mul_neg, mul_one]
          have hval : ((a : ℤ) : ZMod p) = ((i.1 : ℤ) - (j.1 : ℤ) + (n : ℤ) - 1 : ℤ) := by
            rw [ha_eq]
          have hval' : (a : ZMod p) = ((i.1 : ℤ) - (j.1 : ℤ) - 1 : ℤ) := by
            calc (a : ZMod p) = ((a : ℤ) : ZMod p) := by simp
              _ = (((i.1 : ℤ) - (j.1 : ℤ) + (n : ℤ) - 1 : ℤ) : ZMod p) := hval
              _ = (((i.1 : ℤ) - (j.1 : ℤ) - 1 : ℤ) : ZMod p) := by
                    push_cast; rw [hn_zmod]; ring
          rw [hval']
          push_cast; ring
        · have hnc : ¬ (((p : ℤ) - 1) ∣ ((i.1 : ℤ) - (j.1 : ℤ) - 1) ∧
              (i.1 : ℤ) - (j.1 : ℤ) ≠ 2 - ((p ^ k : ℕ) : ℤ)) := fun h => hdiv (hdvd_iff.mp h.1)
          simp only [hnc, hdiv, ↓reduceIte, mul_zero]
  -- Step 2: Gram matrices A = U' * U, B = V' * U, Bt = U' * V, C = V' * V
  let A : Matrix (ZMod p) (ZMod p) (ZMod p) := U' * U
  let B : Matrix (ZMod p) (ZMod p) (ZMod p) := V' * U
  let Bt : Matrix (ZMod p) (ZMod p) (ZMod p) := U' * V
  let C : Matrix (ZMod p) (ZMod p) (ZMod p) := V' * V
  have hA_eq : ∀ s t : ZMod p, A s t = if s = t then 0 else 1 := by
    intro s t
    change (∑ i : Fin n, s ^ (n - 1 - i.1) * t ^ i.1) = _
    by_cases hst : s = t
    · simp only [hst, ↓reduceIte]
      have hterm : ∀ i : Fin n, t ^ (n - 1 - i.1) * t ^ i.1 = t ^ (n - 1) := fun i => by
        rw [← pow_add]; congr 1; omega
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hn_zmod, zero_mul]
    · simp only [hst, ↓reduceIte]
      have hmul : (t - s) * (∑ i : Fin n, s ^ (n - 1 - i.1) * t ^ i.1) = t - s := by
        have hgeom : (∑ i : Fin n, s ^ (n - 1 - i.1) * t ^ i.1) * (t - s) = t ^ n - s ^ n := by
          rw [Finset.sum_mul]
          have hsub : ∀ i : Fin n,
              s ^ (n - 1 - i.1) * t ^ i.1 * (t - s) =
                s ^ (n - 1 - i.1) * t ^ (i.1 + 1) - s ^ (n - i.1) * t ^ i.1 := by
            intro i
            have hi : n - 1 - i.1 + 1 = n - i.1 := by omega
            calc s ^ (n - 1 - i.1) * t ^ i.1 * (t - s)
                = s ^ (n - 1 - i.1) * (t ^ i.1 * t) - (s ^ (n - 1 - i.1) * s) * t ^ i.1 := by ring
              _ = s ^ (n - 1 - i.1) * t ^ (i.1 + 1) - s ^ (n - i.1) * t ^ i.1 := by
                    rw [← pow_succ, ← pow_succ, hi]
          simp_rw [hsub]
          rw [Fin.sum_univ_eq_sum_range
            (fun m => s ^ (n - 1 - m) * t ^ (m + 1) - s ^ (n - m) * t ^ m)]
          have htel : ∀ m : ℕ, m ≤ n →
              (∑ i ∈ Finset.range m,
                  (s ^ (n - 1 - i) * t ^ (i + 1) - s ^ (n - i) * t ^ i)) =
                s ^ (n - m) * t ^ m - s ^ n := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, ih (by omega)]
              have hm1 : n - 1 - m = n - (m + 1) := by omega
              rw [hm1]; ring
          have := htel n le_rfl
          simpa using this
        have ht : t ^ n = t := ZMod.pow_card_pow t
        have hs : s ^ n = s := ZMod.pow_card_pow s
        linear_combination hgeom + ht - hs
      have hne : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
      exact mul_left_cancel₀ hne (by rw [hmul, mul_one])
  have hB_rev : ∀ s t : ZMod p,
      B s t = ∑ j : Fin n, (j.1 : ZMod p) * s ^ (j.1 - 1) * t ^ (n - 1 - j.1) := by
    intro s t
    change (∑ i : Fin n, ((n - 1 - i.1 : ℕ) : ZMod p) * s ^ (n - 1 - i.1 - 1) * t ^ i.1) = _
    symm
    refine Fintype.sum_equiv revE _ _ fun i => ?_
    rw [hrev_val i, show n - 1 - (n - 1 - i.1) = i.1 by omega]
  have hB_eq : ∀ s t : ZMod p, B s t = (t - s)⁻¹ := by
    intro s t
    rw [hB_rev s t]
    by_cases hst : s = t
    · rw [hst, sub_self, _root_.inv_zero]
      have hterm : ∀ j : Fin n,
          (j.1 : ZMod p) * t ^ (j.1 - 1) * t ^ (n - 1 - j.1) =
            (j.1 : ZMod p) * t ^ (n - 2) := by
        intro j
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · rw [mul_assoc, ← pow_add]
          congr 2; omega
      simp_rw [hterm, ← Finset.sum_mul]
      have hsum_j : (∑ j : Fin n, (j.1 : ZMod p)) = 0 := by
        have h2 := two_mul_sum_fin_int n
        have h2z : (2 : ZMod p) * (∑ j : Fin n, (j.1 : ZMod p)) = 0 := by
          have hc := congr_arg (Int.cast : ℤ → ZMod p) h2
          push_cast at hc
          rw [hn_zmod, zero_mul] at hc
          exact hc
        exact (mul_eq_zero.mp h2z).resolve_left h2_ne
      rw [hsum_j, zero_mul]
    · have hmul : (s - t) * (∑ j : Fin n, (j.1 : ZMod p) * s ^ (j.1 - 1) * t ^ (n - 1 - j.1)) =
          -A s t := by
        have hs_part :
            s * (∑ j : Fin n, (j.1 : ZMod p) * s ^ (j.1 - 1) * t ^ (n - 1 - j.1)) =
              ∑ j : Fin n, (j.1 : ZMod p) * s ^ j.1 * t ^ (n - 1 - j.1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj0 : j.1 = 0
          · simp [hj0]
          · have : s * s ^ (j.1 - 1) = s ^ j.1 := by
              rw [← pow_succ', show j.1 - 1 + 1 = j.1 by omega]
            calc s * ((j.1 : ZMod p) * s ^ (j.1 - 1) * t ^ (n - 1 - j.1))
                = (j.1 : ZMod p) * (s * s ^ (j.1 - 1)) * t ^ (n - 1 - j.1) := by ring
              _ = (j.1 : ZMod p) * s ^ j.1 * t ^ (n - 1 - j.1) := by rw [this]
        have ht_part :
            t * (∑ j : Fin n, (j.1 : ZMod p) * s ^ (j.1 - 1) * t ^ (n - 1 - j.1)) =
              ∑ m ∈ Finset.range (n - 1),
                ((m + 1 : ℕ) : ZMod p) * s ^ m * t ^ (n - 1 - m) := by
          rw [Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun m => t * ((m : ZMod p) * s ^ (m - 1) * t ^ (n - 1 - m)))]
          have hn_s : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn_s, Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmlt : m < n - 1 := Finset.mem_range.mp hm
          have hpow : t * t ^ (n - 1 - (m + 1)) = t ^ (n - 1 - m) := by
            rw [← pow_succ', show n - 1 - (m + 1) + 1 = n - 1 - m by omega]
          have hsub1 : m + 1 - 1 = m := by omega
          rw [hsub1]
          calc t * (((m + 1 : ℕ) : ZMod p) * s ^ m * t ^ (n - 1 - (m + 1)))
              = ((m + 1 : ℕ) : ZMod p) * s ^ m * (t * t ^ (n - 1 - (m + 1))) := by ring
            _ = ((m + 1 : ℕ) : ZMod p) * s ^ m * t ^ (n - 1 - m) := by rw [hpow]
        have hs_split :
            (∑ j : Fin n, (j.1 : ZMod p) * s ^ j.1 * t ^ (n - 1 - j.1)) =
              (∑ m ∈ Finset.range (n - 1), (m : ZMod p) * s ^ m * t ^ (n - 1 - m)) +
                ((n - 1 : ℕ) : ZMod p) * s ^ (n - 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun m => (m : ZMod p) * s ^ m * t ^ (n - 1 - m))]
          have hn_s : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn_s, Finset.sum_range_succ]
          simp
        have hA_split :
            A s t = (∑ m ∈ Finset.range (n - 1), s ^ m * t ^ (n - 1 - m)) + s ^ (n - 1) := by
          have hArev : A s t = ∑ j : Fin n, s ^ j.1 * t ^ (n - 1 - j.1) := by
            change (∑ i : Fin n, s ^ (n - 1 - i.1) * t ^ i.1) = _
            symm
            refine Fintype.sum_equiv revE _ _ fun i => ?_
            rw [hrev_val i, show n - 1 - (n - 1 - i.1) = i.1 by omega]
          rw [hArev, Fin.sum_univ_eq_sum_range (fun m => s ^ m * t ^ (n - 1 - m))]
          have hn_s : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn_s, Finset.sum_range_succ]
          simp
        have hdiff :
            (∑ m ∈ Finset.range (n - 1), (m : ZMod p) * s ^ m * t ^ (n - 1 - m)) -
              (∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ZMod p) * s ^ m * t ^ (n - 1 - m)) =
              -(∑ m ∈ Finset.range (n - 1), s ^ m * t ^ (n - 1 - m)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          push_cast; ring
        have hnm1 : ((n - 1 : ℕ) : ZMod p) = -1 := by
          have h1 : (((n - 1) + 1 : ℕ) : ZMod p) = (n : ZMod p) := by
            rw [show (n - 1) + 1 = n by omega]
          push_cast at h1
          rw [hn_zmod] at h1
          linear_combination h1
        calc (s - t) * (∑ j : Fin n, (j.1 : ZMod p) * s ^ (j.1 - 1) * t ^ (n - 1 - j.1))
            = s * (∑ j : Fin n, (j.1 : ZMod p) * s ^ (j.1 - 1) * t ^ (n - 1 - j.1)) -
                t * (∑ j : Fin n, (j.1 : ZMod p) * s ^ (j.1 - 1) * t ^ (n - 1 - j.1)) := by ring
          _ = ((∑ m ∈ Finset.range (n - 1), (m : ZMod p) * s ^ m * t ^ (n - 1 - m)) -
                (∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ZMod p) * s ^ m * t ^ (n - 1 - m))) +
                ((n - 1 : ℕ) : ZMod p) * s ^ (n - 1) := by
                  rw [hs_part, ht_part, hs_split]; ring
          _ = -(∑ m ∈ Finset.range (n - 1), s ^ m * t ^ (n - 1 - m)) + (-1) * s ^ (n - 1) := by
                  rw [hdiff, hnm1]
          _ = -A s t := by rw [hA_split]; ring
      rw [hA_eq s t] at hmul
      simp only [hst, ↓reduceIte] at hmul
      have hne : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
      have hmul' : (t - s) * (∑ j : Fin n, (j.1 : ZMod p) * s ^ (j.1 - 1) * t ^ (n - 1 - j.1)) = 1 := by
        linear_combination -hmul
      exact mul_left_cancel₀ hne (by rw [hmul', mul_inv_cancel₀ hne])
  have hBt_eq : Bt = -B := by
    ext s t
    have hBt_st : Bt s t = B t s := by
      change (∑ i : Fin n, s ^ (n - 1 - i.1) * ((i.1 : ZMod p) * t ^ (i.1 - 1))) = _
      rw [hB_rev t s]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hBt_st, Matrix.neg_apply, hB_eq t s, hB_eq s t, ← inv_neg, neg_sub]
  have hC_rev : ∀ s t : ZMod p,
      C s t = ∑ j : Fin n, (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p) *
        s ^ (j.1 - 1) * t ^ (n - 1 - j.1 - 1) := by
    intro s t
    change (∑ i : Fin n, ((n - 1 - i.1 : ℕ) : ZMod p) * s ^ (n - 1 - i.1 - 1) *
        ((i.1 : ZMod p) * t ^ (i.1 - 1))) = _
    symm
    refine Fintype.sum_equiv revE _ _ fun i => ?_
    rw [hrev_val i, show n - 1 - (n - 1 - i.1) = i.1 by omega]
    ring
  have hC_eq : ∀ s t : ZMod p, C s t = -2 * ((t - s)⁻¹) ^ 2 := by
    intro s t
    rw [hC_rev s t]
    by_cases hst : s = t
    · rw [hst, sub_self, _root_.inv_zero, zero_pow (by decide), mul_zero]
      have hterm : ∀ j : Fin n,
          (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p) * t ^ (j.1 - 1) * t ^ (n - 1 - j.1 - 1) =
            (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p) * t ^ (n - 3) := by
        intro j
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · by_cases hjn : j.1 = n - 1
          · simp [hjn]
          · rw [mul_assoc, ← pow_add]
            congr 2; omega
      simp_rw [hterm, ← Finset.sum_mul]
      have hsum_c : (∑ j : Fin n, (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p)) = 0 := by
        have hint : 6 * (∑ j : Fin n, (j.1 : ℤ) * ((n - 1 - j.1 : ℕ) : ℤ)) =
            (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
          have hexp : ∀ j : Fin n,
              (j.1 : ℤ) * ((n - 1 - j.1 : ℕ) : ℤ) =
                ((n : ℤ) - 1) * (j.1 : ℤ) - (j.1 : ℤ) ^ 2 := by
            intro j
            have hcast : ((n - 1 - j.1 : ℕ) : ℤ) = (n : ℤ) - 1 - (j.1 : ℤ) := by omega
            rw [hcast]; ring
          simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h1 := two_mul_sum_fin_int n
          have h2 := six_mul_sum_sq_fin_int n
          linear_combination 3 * ((n : ℤ) - 1) * h1 - h2
        have h6z : (6 : ZMod p) * (∑ j : Fin n, (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p)) = 0 := by
          have hc := congr_arg (Int.cast : ℤ → ZMod p) hint
          push_cast at hc
          rw [hn_zmod, zero_mul, zero_mul] at hc
          exact hc
        exact (mul_eq_zero.mp h6z).resolve_left h6_ne
      rw [hsum_c, zero_mul]
    · have hmul : (s - t) * (∑ j : Fin n, (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p) *
            s ^ (j.1 - 1) * t ^ (n - 1 - j.1 - 1)) = B s t - B t s := by
        have hs_part :
            s * (∑ j : Fin n, (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p) *
                s ^ (j.1 - 1) * t ^ (n - 1 - j.1 - 1)) =
              ∑ m ∈ Finset.range (n - 1),
                (m : ZMod p) * ((n - 1 - m : ℕ) : ZMod p) * s ^ m * t ^ (n - 2 - m) := by
          rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m =>
            s * ((m : ZMod p) * ((n - 1 - m : ℕ) : ZMod p) * s ^ (m - 1) * t ^ (n - 1 - m - 1)))]
          have hn_s : n = (n - 1) + 1 := by omega
          rw [show Finset.range n = Finset.range ((n - 1) + 1) from congrArg Finset.range hn_s]
          rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmlt : m < n - 1 := Finset.mem_range.mp hm
          have hsub : n - 1 - m - 1 = n - 2 - m := by omega
          rw [hsub]
          by_cases hm0 : m = 0
          · simp [hm0]
          · have hpows : s * s ^ (m - 1) = s ^ m := by
              rw [← pow_succ', show m - 1 + 1 = m by omega]
            calc s * ((m : ZMod p) * ((n - 1 - m : ℕ) : ZMod p) * s ^ (m - 1) * t ^ (n - 2 - m))
                = (m : ZMod p) * ((n - 1 - m : ℕ) : ZMod p) * (s * s ^ (m - 1)) * t ^ (n - 2 - m) := by ring
              _ = (m : ZMod p) * ((n - 1 - m : ℕ) : ZMod p) * s ^ m * t ^ (n - 2 - m) := by rw [hpows]
        have ht_part :
            t * (∑ j : Fin n, (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p) *
                s ^ (j.1 - 1) * t ^ (n - 1 - j.1 - 1)) =
              ∑ m ∈ Finset.range (n - 1),
                ((m + 1 : ℕ) : ZMod p) * ((n - 2 - m : ℕ) : ZMod p) * s ^ m * t ^ (n - 2 - m) := by
          rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m =>
            t * ((m : ZMod p) * ((n - 1 - m : ℕ) : ZMod p) * s ^ (m - 1) * t ^ (n - 1 - m - 1)))]
          have hn_s : n = (n - 1) + 1 := by omega
          rw [show Finset.range n = Finset.range ((n - 1) + 1) from congrArg Finset.range hn_s]
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmlt : m < n - 1 := Finset.mem_range.mp hm
          have hsub1 : m + 1 - 1 = m := by omega
          have hsub2 : n - 1 - (m + 1) = n - 2 - m := by omega
          rw [hsub1, hsub2]
          by_cases hlast : m = n - 2
          · have hzero : n - 2 - m = 0 := by omega
            simp [hzero]
          · have hpowt : t * t ^ (n - 2 - m - 1) = t ^ (n - 2 - m) := by
              rw [← pow_succ', show n - 2 - m - 1 + 1 = n - 2 - m by omega]
            calc t * (((m + 1 : ℕ) : ZMod p) * ((n - 2 - m : ℕ) : ZMod p) * s ^ m * t ^ (n - 2 - m - 1))
                = ((m + 1 : ℕ) : ZMod p) * ((n - 2 - m : ℕ) : ZMod p) * s ^ m *
                    (t * t ^ (n - 2 - m - 1)) := by ring
              _ = ((m + 1 : ℕ) : ZMod p) * ((n - 2 - m : ℕ) : ZMod p) * s ^ m * t ^ (n - 2 - m) := by
                    rw [hpowt]
        have hBst_range :
            B s t = ∑ m ∈ Finset.range (n - 1),
              ((m + 1 : ℕ) : ZMod p) * s ^ m * t ^ (n - 2 - m) := by
          rw [hB_rev s t,
            Fin.sum_univ_eq_sum_range (fun m => (m : ZMod p) * s ^ (m - 1) * t ^ (n - 1 - m))]
          have hn_s : n = (n - 1) + 1 := by omega
          rw [show Finset.range n = Finset.range ((n - 1) + 1) from congrArg Finset.range hn_s]
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show m + 1 - 1 = m by omega, show n - 1 - (m + 1) = n - 2 - m by omega]
        have hBts_range :
            B t s = ∑ m ∈ Finset.range (n - 1),
              ((n - 1 - m : ℕ) : ZMod p) * s ^ m * t ^ (n - 2 - m) := by
          rw [hB_rev t s,
            Fin.sum_univ_eq_sum_range (fun m => (m : ZMod p) * t ^ (m - 1) * s ^ (n - 1 - m))]
          have hn_s : n = (n - 1) + 1 := by omega
          rw [show Finset.range n = Finset.range ((n - 1) + 1) from congrArg Finset.range hn_s]
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, add_zero]
          symm
          refine Finset.sum_bij (fun m _ => n - 2 - m)
            (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
            (fun m₁ hm₁ m₂ hm₂ heq => by
              have h1 := Finset.mem_range.mp hm₁
              have h2 := Finset.mem_range.mp hm₂
              omega)
            (fun r hr => ⟨n - 2 - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
              by have := Finset.mem_range.mp hr; omega⟩)
            (fun m hm => by
              have hmlt := Finset.mem_range.mp hm
              have h1 : n - 2 - m + 1 = n - 1 - m := by omega
              have h2 : n - 1 - m - 1 = n - 2 - m := by omega
              have h3 : n - 1 - (n - 1 - m) = m := by omega
              rw [h1, h2, h3]; ring)
        calc (s - t) * (∑ j : Fin n, (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p) *
                s ^ (j.1 - 1) * t ^ (n - 1 - j.1 - 1))
            = s * (∑ j : Fin n, (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p) *
                  s ^ (j.1 - 1) * t ^ (n - 1 - j.1 - 1)) -
                t * (∑ j : Fin n, (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p) *
                  s ^ (j.1 - 1) * t ^ (n - 1 - j.1 - 1)) := by ring
          _ = ∑ m ∈ Finset.range (n - 1),
                ((m : ZMod p) * ((n - 1 - m : ℕ) : ZMod p) -
                  ((m + 1 : ℕ) : ZMod p) * ((n - 2 - m : ℕ) : ZMod p)) *
                  s ^ m * t ^ (n - 2 - m) := by
                rw [hs_part, ht_part, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ m ∈ Finset.range (n - 1),
                (((m + 1 : ℕ) : ZMod p) - ((n - 1 - m : ℕ) : ZMod p)) *
                  s ^ m * t ^ (n - 2 - m) := by
                refine Finset.sum_congr rfl fun m hm => ?_
                have hmlt := Finset.mem_range.mp hm
                have hc1 : ((n - 1 - m : ℕ) : ZMod p) = -1 - (m : ZMod p) := by
                  have : (n - 1 - m) + (m + 1) = n := by omega
                  have h := congr_arg (Nat.cast : ℕ → ZMod p) this
                  push_cast at h; rw [hn_zmod] at h
                  linear_combination h
                have hc2 : ((n - 2 - m : ℕ) : ZMod p) = -2 - (m : ZMod p) := by
                  have : (n - 2 - m) + (m + 2) = n := by omega
                  have h := congr_arg (Nat.cast : ℕ → ZMod p) this
                  push_cast at h; rw [hn_zmod] at h
                  linear_combination h
                rw [hc1, hc2]; push_cast; ring
          _ = B s t - B t s := by
                rw [hBst_range, hBts_range, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun m _ => by ring
      rw [hB_eq s t, hB_eq t s] at hmul
      have hne : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
      have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hst
      have hneg : (s - t)⁻¹ = -(t - s)⁻¹ := by rw [← inv_neg, neg_sub]
      rw [hneg] at hmul
      have hmul' : (s - t) * (∑ j : Fin n, (j.1 : ZMod p) * ((n - 1 - j.1 : ℕ) : ZMod p) *
            s ^ (j.1 - 1) * t ^ (n - 1 - j.1 - 1)) = (s - t) * (-2 * ((t - s)⁻¹) ^ 2) := by
        rw [hmul]
        field_simp [hne, hst_ne]
        ring
      exact mul_left_cancel₀ hst_ne hmul'
  -- Step 3: Commutativity and B^2 + A * C = 0
  have hA_ker : A = Matrix.of (fun s t : ZMod p => if t - s = 0 then (0 : ZMod p) else 1) := by
    ext s t; simp only [Matrix.of_apply, hA_eq, sub_eq_zero, eq_comm]
  have hB_ker : B = Matrix.of (fun s t : ZMod p => (t - s)⁻¹) := by
    ext s t; simp only [Matrix.of_apply, hB_eq]
  have hC_ker : C = Matrix.of (fun s t : ZMod p => -2 * ((t - s)⁻¹) ^ 2) := by
    ext s t; simp only [Matrix.of_apply, hC_eq]
  have hAB : A * B = B * A := by
    rw [hA_ker, hB_ker]
    exact diff_kernel_mul_comm (fun x => if x = 0 then (0 : ZMod p) else 1) (fun x => x⁻¹)
  have hBC : B * C = C * B := by
    rw [hB_ker, hC_ker]
    exact diff_kernel_mul_comm (fun x => x⁻¹) (fun x => -2 * (x⁻¹) ^ 2)
  have hAC : A * C = C * A := by
    rw [hA_ker, hC_ker]
    exact diff_kernel_mul_comm (fun x => if x = 0 then (0 : ZMod p) else 1)
      (fun x => -2 * (x⁻¹) ^ 2)
  have hBB_AC : B * B + A * C = 0 := by
    ext s t
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, hA_eq, hB_eq, hC_eq]
    have hAC_val : (∑ r : ZMod p, (if s = r then (0 : ZMod p) else 1) * (-2 * ((t - r)⁻¹) ^ 2)) =
        2 * ((t - s)⁻¹) ^ 2 := by
      have hsplit : (∑ r : ZMod p, (if s = r then (0 : ZMod p) else 1) * (-2 * ((t - r)⁻¹) ^ 2)) +
          (-2 * ((t - s)⁻¹) ^ 2) = ∑ r : ZMod p, -2 * ((t - r)⁻¹) ^ 2 := by
        have h1 : (∑ r : ZMod p, (if s = r then (0 : ZMod p) else 1) * (-2 * ((t - r)⁻¹) ^ 2)) =
            ∑ r ∈ Finset.univ.erase s, (-2 * ((t - r)⁻¹) ^ 2) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
          simp only [↓reduceIte, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hne : s ≠ r := (Finset.ne_of_mem_erase hr).symm
          simp [hne]
        rw [h1]
        exact Finset.sum_erase_add Finset.univ (fun r => -2 * ((t - r)⁻¹) ^ 2) (Finset.mem_univ s)
      have htot : (∑ r : ZMod p, -2 * ((t - r)⁻¹) ^ 2) = 0 := by
        rw [← Finset.mul_sum]
        have hre : (∑ r : ZMod p, ((t - r)⁻¹) ^ 2) = ∑ x : ZMod p, (x⁻¹) ^ 2 :=
          Fintype.sum_equiv (Equiv.subLeft t) _ _ fun _ => rfl
        rw [hre, zmod_sum_inv_sq hp, mul_zero]
      linear_combination hsplit + htot
    rw [hAC_val]
    by_cases hst : s = t
    · rw [hst, sub_self, _root_.inv_zero, zero_pow (by decide), mul_zero, add_zero]
      have hterm : ∀ r : ZMod p, (r - t)⁻¹ * (t - r)⁻¹ = -((r - t)⁻¹) ^ 2 := by
        intro r
        rw [show (t - r)⁻¹ = -(r - t)⁻¹ by rw [← inv_neg, neg_sub]]
        ring
      simp_rw [hterm, Finset.sum_neg_distrib]
      have hre : (∑ r : ZMod p, ((r - t)⁻¹) ^ 2) = ∑ x : ZMod p, (x⁻¹) ^ 2 :=
        Fintype.sum_equiv (Equiv.subRight t) _ _ fun _ => rfl
      rw [hre, zmod_sum_inv_sq hp, neg_zero]
    · have hne : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
      have hpf : ∀ r : ZMod p,
          (r - s)⁻¹ * (t - r)⁻¹ +
            (if r = s then ((t - s)⁻¹) ^ 2 else 0) +
            (if r = t then ((t - s)⁻¹) ^ 2 else 0) =
            (t - s)⁻¹ * ((r - s)⁻¹ + (t - r)⁻¹) := by
        intro r
        by_cases hrs : r = s
        · subst hrs
          simp only [↓reduceIte, sub_self, _root_.inv_zero, hst, add_zero]
          ring
        · by_cases hrt : r = t
          · subst hrt
            simp only [↓reduceIte, sub_self, _root_.inv_zero, add_zero, Ne.symm hst]
            ring
          · simp only [hrs, hrt, ↓reduceIte, add_zero]
            have h1 : r - s ≠ 0 := sub_ne_zero.mpr hrs
            have h2 : t - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrt)
            field_simp [hne, h1, h2]
            ring
      have hsum_eq : (∑ r : ZMod p, ((r - s)⁻¹ * (t - r)⁻¹ +
            (if r = s then ((t - s)⁻¹) ^ 2 else 0) +
            (if r = t then ((t - s)⁻¹) ^ 2 else 0))) =
          ∑ r : ZMod p, (t - s)⁻¹ * ((r - s)⁻¹ + (t - r)⁻¹) :=
        Finset.sum_congr rfl fun r _ => hpf r
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum] at hsum_eq
      have hs1 : (∑ r : ZMod p, (r - s)⁻¹) = 0 := by
        have hre : (∑ r : ZMod p, (r - s)⁻¹) = ∑ x : ZMod p, x⁻¹ :=
          Fintype.sum_equiv (Equiv.subRight s) _ _ fun _ => rfl
        rw [hre, zmod_sum_inv hp]
      have hs2 : (∑ r : ZMod p, (t - r)⁻¹) = 0 := by
        have hre : (∑ r : ZMod p, (t - r)⁻¹) = ∑ x : ZMod p, x⁻¹ :=
          Fintype.sum_equiv (Equiv.subLeft t) _ _ fun _ => rfl
        rw [hre, zmod_sum_inv hp]
      rw [hs1, hs2, add_zero, mul_zero] at hsum_eq
      linear_combination hsum_eq
  -- Step 4: Expand (U * V' + V * U')^3 = 0 via the four block identities
  have h1 : B * B + C * A = 0 := by rw [← hAC]; exact hBB_AC
  have h2 : B * C + C * Bt = 0 := by rw [hBt_eq, Matrix.mul_neg, hBC, add_neg_cancel]
  have h3 : A * B + Bt * A = 0 := by rw [hBt_eq, Matrix.neg_mul, hAB, add_neg_cancel]
  have h4 : A * C + Bt * Bt = 0 := by
    rw [hBt_eq, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_comm]; exact hBB_AC
  have hT2 : (U * V' + V * U') * (U * V' + V * U') =
      U * B * V' + U * C * U' + V * A * V' + V * Bt * U' := by
    have e1 : U * V' * (U * V') = U * B * V' := by simp only [B, Matrix.mul_assoc]
    have e2 : U * V' * (V * U') = U * C * U' := by simp only [C, Matrix.mul_assoc]
    have e3 : V * U' * (U * V') = V * A * V' := by simp only [A, Matrix.mul_assoc]
    have e4 : V * U' * (V * U') = V * Bt * U' := by simp only [Bt, Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3, e4]
    abel
  rw [hfac, hT2]
  have hT3 : (U * B * V' + U * C * U' + V * A * V' + V * Bt * U') * (U * V' + V * U') =
      U * (B * B + C * A) * V' + U * (B * C + C * Bt) * U' +
      V * (A * B + Bt * A) * V' + V * (A * C + Bt * Bt) * U' := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    change U * (B * (V' * (U * V'))) + U * (C * (U' * (U * V'))) +
        V * (A * (V' * (U * V'))) + V * (Bt * (U' * (U * V'))) +
        (U * (B * (V' * (V * U'))) + U * (C * (U' * (V * U'))) +
        V * (A * (V' * (V * U'))) + V * (Bt * (U' * (V * U')))) =
      U * (B * (B * V')) + U * (C * (A * V')) +
        (U * (B * (C * U')) + U * (C * (Bt * U'))) +
        (V * (A * (B * V')) + V * (Bt * (A * V'))) +
        (V * (A * (C * U')) + V * (Bt * (Bt * U')))
    have eVU : V' * (U * V') = B * V' := by rw [← Matrix.mul_assoc]
    have eUU : U' * (U * V') = A * V' := by rw [← Matrix.mul_assoc]
    have eVV : V' * (V * U') = C * U' := by rw [← Matrix.mul_assoc]
    have eUV : U' * (V * U') = Bt * U' := by rw [← Matrix.mul_assoc]
    rw [eVU, eUU, eVV, eUV]
    abel
  rw [hT3, h1, h2, h3, h4]
  simp

/-- **Claim 3 (Theorem R):** For every prime `p ≥ 5` and integer `k ≥ 2`, the `p^k × p^k`
Toeplitz matrix `theoremRMatrix p k` over `ZMod p` is exotic and satisfies `T^3 = 0`. -/
theorem theorem_R
    (p : ℕ) [Fact (Nat.Prime p)] (hp : 5 ≤ p) (k : ℕ) (hk : 2 ≤ k) :
    IsExoticToeplitz (theoremRMatrix p k) ∧
    theoremRMatrix p k * theoremRMatrix p k * theoremRMatrix p k = 0 :=
  ⟨⟨theoremRMatrix_isToeplitz p k, theoremRMatrix_not_isInClass hp hk⟩,
   theoremRMatrix_cube_zero hp hk⟩

/-- Pushing an exotic cube-zero matrix forward along a field homomorphism preserves exoticness
and cube-zero. -/
theorem inE3_map {K F : Type} [Field K] [Field F] (φ : K →+* F) {n : ℕ} (hn : InE3 K n) :
    InE3 F n := by
  rcases hn with ⟨hn1, T, ⟨hT, hnc⟩, h3⟩
  let T' : Matrix (Fin n) (Fin n) F := T.map φ
  have hT' : IsToeplitz T' := fun i₁ j₁ i₂ j₂ hij => by
    simp only [T', Matrix.map_apply, hT i₁ j₁ i₂ j₂ hij]
  have hnc' : ¬ IsInClass T' := by
    rcases n with _ | m
    · omega
    rw [isInClass_iff_minors_zero T' hT']
    rw [isInClass_iff_minors_zero T hT] at hnc
    intro hmin
    apply hnc
    intro k₁ k₂
    have hm := hmin k₁ k₂
    simp only [T', Matrix.map_apply, ← map_mul] at hm
    exact φ.injective hm
  have h3' : T' * T' * T' = 0 := by
    have hm : T' * T' * T' = (T * T * T).map φ := by
      simp [T', Matrix.map_mul]
    rw [hm, h3, Matrix.map_zero φ (map_zero φ)]
  exact ⟨hn1, T', ⟨hT', hnc'⟩, h3'⟩

/-- **Claim 3 (Multiples over any field of characteristic `p ≥ 5`):** For every prime `p ≥ 5`,
field `F` of characteristic `p`, `k ≥ 2`, and `m ≥ 1`, `m * p ^ k ∈ E3(F)`. -/
theorem inE3_prime_pow_mul
    (F : Type) [Field F] (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 5 ≤ p)
    (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    InE3 F (m * p ^ k) := by
  have hbase : InE3 (ZMod p) (p ^ k) := by
    have hn1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    exact ⟨hn1, theoremRMatrix p k, theorem_R p hp k hk⟩
  have hF : InE3 F (p ^ k) := inE3_map (ZMod.castHom (dvd_refl p) F) hbase
  exact inE3_mul F (p ^ k) m hm hF

end ToeplitzCubeZeroE3
