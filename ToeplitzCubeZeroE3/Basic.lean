/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ToeplitzCubeZeroE3.Defs

/-!
# Basic Results and Small-Size Theorems (`ToeplitzCubeZeroE3.Basic`)

Proves:
- Class criterion (`class_criterion`: `IsInClass T ↔ IsToeplitz (T * T) ↔ rank [α; β] ≤ 1`)
- Small-size exclusions (`not_inE3_one_two`)
- Closure under multiples (`inE3_mul`, Lemma F4)
- Characteristic 3 size-3 class containment (`nilpotent_three_inClass_char_three`, Theorem N3(b); yielding `3 ∉ E3(F)` via `not_inE3_three_char_three`)
- Characteristic ≥ 5 size-3 witness (`inE3_three_ge_five`)
- Size-4 existence when `-1` is a square in char `≠ 2` (`inE3_four_of_exists_sq_neg_one`,
  Theorem C4(b) existence direction)
-/

@[expose] public section

namespace ToeplitzCubeZeroE3

open Matrix

/-- A matrix `M` on `Fin (m + 1)` is Toeplitz iff every diagonal step `(i, j) → (i + 1, j + 1)`
preserves the entry. -/
theorem isToeplitz_iff_step {F : Type} {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    IsToeplitz M ↔ ∀ i j : Fin m, M i.succ j.succ = M i.castSucc j.castSucc := by
  constructor
  · intro hM i j
    exact hM i.succ j.succ i.castSucc j.castSucc (by simp [Fin.val_succ, Fin.val_castSucc]; omega)
  · intro hstep
    have hshift : ∀ (k : ℕ) (i j : Fin (m + 1)) (hi : i.1 + k < m + 1) (hj : j.1 + k < m + 1),
        M ⟨i.1 + k, hi⟩ ⟨j.1 + k, hj⟩ = M i j := by
      intro k
      induction k with
      | zero =>
        intro i j hi hj
        simp
      | succ k ih =>
        intro i j hi hj
        let i' : Fin m := ⟨i.1 + k, by omega⟩
        let j' : Fin m := ⟨j.1 + k, by omega⟩
        have h1 : M i'.succ j'.succ = M i'.castSucc j'.castSucc := hstep i' j'
        have h2 : M ⟨i.1 + k, by omega⟩ ⟨j.1 + k, by omega⟩ = M i j := ih i j (by omega) (by omega)
        simpa [i', j', Fin.succ, Fin.castSucc, Nat.add_assoc] using h1.trans h2
    intro i₁ j₁ i₂ j₂ hij
    rcases le_total i₁.1 i₂.1 with hle | hle
    · have h := hshift (i₂.1 - i₁.1) i₁ j₁ (by omega) (by omega)
      have heq1 : (⟨i₁.1 + (i₂.1 - i₁.1), by omega⟩ : Fin (m + 1)) = i₂ := Fin.ext (by dsimp; omega)
      have heq2 : (⟨j₁.1 + (i₂.1 - i₁.1), by omega⟩ : Fin (m + 1)) = j₂ := Fin.ext (by dsimp; omega)
      rw [heq1, heq2] at h
      exact h.symm
    · have h := hshift (i₁.1 - i₂.1) i₂ j₂ (by omega) (by omega)
      have heq1 : (⟨i₂.1 + (i₁.1 - i₂.1), by omega⟩ : Fin (m + 1)) = i₁ := Fin.ext (by dsimp; omega)
      have heq2 : (⟨j₂.1 + (i₁.1 - i₂.1), by omega⟩ : Fin (m + 1)) = j₁ := Fin.ext (by dsimp; omega)
      rw [heq1, heq2] at h
      exact h

/-- **Lemma 1 (Product diagonal-step formula):** For any `(m + 1) × (m + 1)` Toeplitz matrix `T`
and `i, j : Fin m`, the diagonal difference of `T * T` is a `2 × 2` minor of `[α; β]`. -/
theorem toeplitz_sq_step {F : Type} [CommRing F] {m : ℕ}
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hT : IsToeplitz T) (i j : Fin m) :
    (T * T) i.succ j.succ - (T * T) i.castSucc j.castSucc =
      T i.succ 0 * T 0 j.succ - T 0 i.rev.succ * T j.rev.succ 0 := by
  simp only [Matrix.mul_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hsum :
      (∑ k : Fin m, T i.succ k.succ * T k.succ j.succ) =
        ∑ k : Fin m, T i.castSucc k.castSucc * T k.castSucc j.castSucc := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : T i.succ k.succ = T i.castSucc k.castSucc :=
      hT i.succ k.succ i.castSucc k.castSucc (by simp [Fin.val_succ, Fin.val_castSucc]; omega)
    have h2 : T k.succ j.succ = T k.castSucc j.castSucc :=
      hT k.succ j.succ k.castSucc j.castSucc (by simp [Fin.val_succ, Fin.val_castSucc]; omega)
    rw [h1, h2]
  have hlast1 : T i.castSucc (Fin.last m) = T 0 i.rev.succ :=
    hT i.castSucc (Fin.last m) 0 i.rev.succ
      (by simp [Fin.val_castSucc, Fin.val_last, Fin.val_succ, Fin.val_rev]; omega)
  have hlast2 : T (Fin.last m) j.castSucc = T j.rev.succ 0 :=
    hT (Fin.last m) j.castSucc j.rev.succ 0
      (by simp [Fin.val_castSucc, Fin.val_last, Fin.val_succ, Fin.val_rev]; omega)
  rw [hsum, hlast1, hlast2]
  ring

/-- A Toeplitz matrix lies in a class iff all `2 × 2` minors of `alphaBetaMatrix T` vanish. -/
theorem isInClass_iff_minors_zero {F : Type} [Field F] {m : ℕ}
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hT : IsToeplitz T) :
    IsInClass T ↔
      ∀ k₁ k₂ : Fin m, T k₁.succ 0 * T 0 k₂.rev.succ = T k₂.succ 0 * T 0 k₁.rev.succ := by
  constructor
  · rintro (hu | hl | ⟨θ, hθ⟩) k₁ k₂
    · have h1 : T k₁.succ 0 = 0 := hu k₁.succ 0 (by simp [Fin.val_succ])
      have h2 : T k₂.succ 0 = 0 := hu k₂.succ 0 (by simp [Fin.val_succ])
      simp [h1, h2]
    · have h1 : T 0 k₂.rev.succ = 0 := hl 0 k₂.rev.succ (by simp [Fin.val_succ])
      have h2 : T 0 k₁.rev.succ = 0 := hl 0 k₁.rev.succ (by simp [Fin.val_succ])
      simp [h1, h2]
    · have h1 : T 0 k₁.rev.succ = θ * T k₁.succ 0 :=
        hθ 0 k₁.rev.succ k₁.succ 0 (by simp [Fin.val_succ, Fin.val_rev]; omega)
      have h2 : T 0 k₂.rev.succ = θ * T k₂.succ 0 :=
        hθ 0 k₂.rev.succ k₂.succ 0 (by simp [Fin.val_succ, Fin.val_rev]; omega)
      rw [h1, h2]
      ring
  · intro hmin
    by_cases hα : ∀ k : Fin m, T k.succ 0 = 0
    · left
      intro i j hij
      let k : Fin m := ⟨i.1 - j.1 - 1, by omega⟩
      have heq : T i j = T k.succ 0 :=
        hT i j k.succ 0 (by simp [k]; omega)
      rw [heq, hα k]
    · push Not at hα
      rcases hα with ⟨k₀, hk₀⟩
      right; right
      refine ⟨T 0 k₀.rev.succ * (T k₀.succ 0)⁻¹, fun i j i' j' hij => ?_⟩
      have hi : i.1 < j.1 := by omega
      have hi' : j'.1 < i'.1 := by omega
      let k : Fin m := ⟨i'.1 - j'.1 - 1, by omega⟩
      have h1 : T i' j' = T k.succ 0 :=
        hT i' j' k.succ 0 (by simp [k]; omega)
      have h2 : T i j = T 0 k.rev.succ :=
        hT i j 0 k.rev.succ (by simp [k, Fin.val_succ, Fin.val_rev]; omega)
      rw [h1, h2]
      have hm := hmin k₀ k
      have hmul : T k₀.succ 0 * T 0 k.rev.succ =
          T k₀.succ 0 * (T 0 k₀.rev.succ * (T k₀.succ 0)⁻¹ * T k.succ 0) := by
        calc T k₀.succ 0 * T 0 k.rev.succ
            = T k.succ 0 * T 0 k₀.rev.succ := hm
          _ = (T k₀.succ 0 * (T k₀.succ 0)⁻¹) * (T 0 k₀.rev.succ * T k.succ 0) := by
                rw [mul_inv_cancel₀ hk₀, one_mul, mul_comm]
          _ = T k₀.succ 0 * (T 0 k₀.rev.succ * (T k₀.succ 0)⁻¹ * T k.succ 0) := by ring
      exact mul_left_cancel₀ hk₀ hmul

/-- Helper: a `2 × m` matrix over a field has rank `≤ 1` iff all its `2 × 2` minors vanish. -/
theorem rank_le_one_iff_minors_zero {F : Type} [Field F] {m : ℕ} (A : Matrix (Fin 2) (Fin m) F) :
    Matrix.rank A ≤ 1 ↔ ∀ k₁ k₂ : Fin m, A 0 k₁ * A 1 k₂ = A 0 k₂ * A 1 k₁ := by
  constructor
  · intro hr k₁ k₂
    by_contra hne
    have hdet : A 0 k₁ * A 1 k₂ - A 0 k₂ * A 1 k₁ ≠ 0 := sub_ne_zero.mpr hne
    let v : Fin 2 → LinearMap.range A.mulVecLin := fun r =>
      if r = 0 then ⟨A.mulVec (Pi.single k₁ 1), ⟨Pi.single k₁ 1, rfl⟩⟩
      else ⟨A.mulVec (Pi.single k₂ 1), ⟨Pi.single k₂ 1, rfl⟩⟩
    have hv0 : ∀ i : Fin 2, (v 0).1 i = A i k₁ := fun i => by
      simp [v, Matrix.mulVec_single]
    have hv1 : ∀ i : Fin 2, (v 1).1 i = A i k₂ := fun i => by
      simp [v, Matrix.mulVec_single]
    have hli : LinearIndependent F v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 * A 0 k₁ + g 1 * A 0 k₂ = 0 := by
        have := congr_fun (congr_arg Subtype.val hg) 0
        simpa [Fin.sum_univ_two, hv0, hv1] using this
      have h1 : g 0 * A 1 k₁ + g 1 * A 1 k₂ = 0 := by
        have := congr_fun (congr_arg Subtype.val hg) 1
        simpa [Fin.sum_univ_two, hv0, hv1] using this
      have hg0 : g 0 = 0 := by
        have hmul : g 0 * (A 0 k₁ * A 1 k₂ - A 0 k₂ * A 1 k₁) = 0 := by
          linear_combination A 1 k₂ * h0 - A 0 k₂ * h1
        exact (mul_eq_zero.mp hmul).resolve_right hdet
      have hg1 : g 1 = 0 := by
        have hmul : g 1 * (A 0 k₁ * A 1 k₂ - A 0 k₂ * A 1 k₁) = 0 := by
          linear_combination A 0 k₁ * h1 - A 1 k₁ * h0
        exact (mul_eq_zero.mp hmul).resolve_right hdet
      intro r
      fin_cases r
      · exact hg0
      · exact hg1
    have hcard : 2 ≤ Matrix.rank A := by
      have := hli.fintype_card_le_finrank
      simpa [Matrix.rank] using this
    omega
  · intro hmin
    have hsub : ∃ u : Fin 2 → F, LinearMap.range A.mulVecLin ≤ Submodule.span F {u} := by
      by_cases h0 : ∀ k : Fin m, A 0 k = 0
      · refine ⟨![0, 1], ?_⟩
        rintro _ ⟨x, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨A.mulVec x 1, ?_⟩
        ext r
        fin_cases r
        · simp [Matrix.mulVec, dotProduct, h0]
        · simp
      · push Not at h0
        rcases h0 with ⟨k₀, hk₀⟩
        let θ : F := A 1 k₀ * (A 0 k₀)⁻¹
        refine ⟨![1, θ], ?_⟩
        rintro _ ⟨x, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨A.mulVec x 0, ?_⟩
        ext r
        fin_cases r
        · simp
        · change A.mulVec x 0 * θ = A.mulVec x 1
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hm := hmin k₀ k
          have hrow : A 1 k = θ * A 0 k := by
            have hmul : A 0 k₀ * A 1 k = A 0 k₀ * (θ * A 0 k) := by
              calc A 0 k₀ * A 1 k
                  = A 0 k * A 1 k₀ := hm
                _ = (A 0 k₀ * (A 0 k₀)⁻¹) * (A 1 k₀ * A 0 k) := by
                      rw [mul_inv_cancel₀ hk₀, one_mul, mul_comm]
                _ = A 0 k₀ * (θ * A 0 k) := by simp only [θ]; ring
            exact mul_left_cancel₀ hk₀ hmul
          rw [hrow]; ring
    rcases hsub with ⟨u, hu⟩
    calc Matrix.rank A
        = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
      _ ≤ Module.finrank F (Submodule.span F ({u} : Set (Fin 2 → F))) :=
            Submodule.finrank_mono hu
      _ ≤ 1 := by
            have hle := finrank_span_le_card (R := F) ({u} : Set (Fin 2 → F))
            simpa using hle

/-- **Claim 0 (Class criterion):** Over any field `F`, an `(m + 1) × (m + 1)` Toeplitz matrix `T`
lies in a class iff `T^2` is Toeplitz iff `rank [α; β] ≤ 1`. -/
theorem class_criterion
    (F : Type) [Field F] (m : ℕ) (T : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (hT : IsToeplitz T) :
    (IsInClass T ↔ IsToeplitz (T * T)) ∧
    (IsInClass T ↔ Matrix.rank (alphaBetaMatrix T) ≤ 1) := by
  have h1 : IsInClass T ↔ IsToeplitz (T * T) := by
    rw [isInClass_iff_minors_zero T hT, isToeplitz_iff_step]
    constructor
    · intro hmin i j
      have hstep := toeplitz_sq_step T hT i j
      have hm := hmin i j.rev
      rw [Fin.rev_rev] at hm
      have hdiff : T i.succ 0 * T 0 j.succ - T 0 i.rev.succ * T j.rev.succ 0 = 0 := by
        linear_combination hm
      rw [hdiff] at hstep
      exact sub_eq_zero.mp hstep
    · intro hstep k₁ k₂
      have hs := toeplitz_sq_step T hT k₁ k₂.rev
      rw [hstep k₁ k₂.rev, sub_self, Fin.rev_rev] at hs
      linear_combination -hs
  have h2 : IsInClass T ↔ Matrix.rank (alphaBetaMatrix T) ≤ 1 := by
    rw [isInClass_iff_minors_zero T hT, rank_le_one_iff_minors_zero]
    simp [alphaBetaMatrix]
  exact ⟨h1, h2⟩

/-- Helper: every `1 × 1` or `2 × 2` Toeplitz matrix over a field lies in a class. -/
theorem isInClass_of_le_two {F : Type} [Field F] {n : ℕ} (hn : n ≤ 2)
    (T : Matrix (Fin n) (Fin n) F) (hT : IsToeplitz T) : IsInClass T := by
  match n with
  | 0 => left; intro i; exact i.elim0
  | 1 => left; intro i j hij; omega
  | 2 =>
    have hrank : Matrix.rank (alphaBetaMatrix T) ≤ 1 := Matrix.rank_le_width (alphaBetaMatrix T)
    exact (class_criterion F 1 T hT).2.mpr hrank
  | n + 3 => omega

/-- **Claim 0 (`1, 2 ∉ E3(F)`):** Over any field `F`, neither `1` nor `2` lies in `E3(F)`. -/
theorem not_inE3_one_two (F : Type) [Field F] :
    ¬ InE3 F 1 ∧ ¬ InE3 F 2 := by
  constructor
  · rintro ⟨_, T, ⟨hT, hnc⟩, _⟩
    exact hnc (isInClass_of_le_two (by omega) T hT)
  · rintro ⟨_, T, ⟨hT, hnc⟩, _⟩
    exact hnc (isInClass_of_le_two (by omega) T hT)

/-- Helper bound: `i.1 / k < n` for `i : Fin (k * n)`. -/
theorem div_lt_of_fin_mul {k n : ℕ} (i : Fin (k * n)) : i.1 / k < n :=
  Nat.div_lt_of_lt_mul i.2

/-- Blow-up of an `n × n` matrix `T` by stride `k`: `T'(i, j) = T(i / k, j / k)` when
`i ≡ j (mod k)`, and `0` otherwise. -/
def blowUpMatrix {F : Type} [Field F] {n : ℕ} (k : ℕ) (_hk : 1 ≤ k)
    (T : Matrix (Fin n) (Fin n) F) : Matrix (Fin (k * n)) (Fin (k * n)) F :=
  fun i j =>
    if i.1 % k = j.1 % k then
      T ⟨i.1 / k, div_lt_of_fin_mul i⟩ ⟨j.1 / k, div_lt_of_fin_mul j⟩
    else 0

theorem blowUpMatrix_mul {F : Type} [Field F] {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (A B : Matrix (Fin n) (Fin n) F) :
    blowUpMatrix k hk A * blowUpMatrix k hk B = blowUpMatrix k hk (A * B) := by
  have hk0 : 0 < k := by omega
  ext i j
  simp only [Matrix.mul_apply, blowUpMatrix]
  by_cases hmod : i.1 % k = j.1 % k
  · rw [if_pos hmod]
    have hfilt :
        (∑ l : Fin (k * n),
            (if i.1 % k = l.1 % k then
                A ⟨i.1 / k, div_lt_of_fin_mul i⟩ ⟨l.1 / k, div_lt_of_fin_mul l⟩
              else 0) *
            (if l.1 % k = j.1 % k then
                B ⟨l.1 / k, div_lt_of_fin_mul l⟩ ⟨j.1 / k, div_lt_of_fin_mul j⟩
              else 0)) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin (k * n) => i.1 % k = l.1 % k),
          A ⟨i.1 / k, div_lt_of_fin_mul i⟩ ⟨l.1 / k, div_lt_of_fin_mul l⟩ *
          B ⟨l.1 / k, div_lt_of_fin_mul l⟩ ⟨j.1 / k, div_lt_of_fin_mul j⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h1 : i.1 % k = l.1 % k
      · have h2 : l.1 % k = j.1 % k := h1.symm.trans hmod
        simp [h1, h2]
      · simp [h1]
    rw [hfilt]
    symm
    refine Finset.sum_bij
      (fun (q : Fin n) _ =>
        (⟨q.1 * k + i.1 % k, by
          have hq : q.1 + 1 ≤ n := q.2
          have hr : i.1 % k < k := Nat.mod_lt _ hk0
          nlinarith⟩ : Fin (k * n)))
      (fun q _ => by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hk0)])
      (fun q₁ _ q₂ _ heq => by
        have hval : q₁.1 * k + i.1 % k = q₂.1 * k + i.1 % k := congr_arg Fin.val heq
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk0 (Nat.add_right_cancel hval)))
      (fun l hl => by
        rw [Finset.mem_filter] at hl
        refine ⟨⟨l.1 / k, div_lt_of_fin_mul l⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        dsimp
        rw [hl.2, mul_comm]
        exact Nat.div_add_mod l.1 k)
      (fun q _ => by
        have hdiv : (q.1 * k + i.1 % k) / k = q.1 := by
          rw [mul_comm q.1 k, Nat.mul_add_div hk0, Nat.div_eq_of_lt (Nat.mod_lt _ hk0), add_zero]
        have hfin : ∀ h, (⟨(q.1 * k + i.1 % k) / k, h⟩ : Fin n) = q := fun _ => Fin.ext hdiv
        simp only [hfin])
  · rw [if_neg hmod]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : i.1 % k = l.1 % k
    · have h2 : l.1 % k ≠ j.1 % k := by omega
      simp [h1, h2]
    · simp [h1]

theorem blowUpMatrix_zero {F : Type} [Field F] {n : ℕ} (k : ℕ) (hk : 1 ≤ k) :
    blowUpMatrix k hk (0 : Matrix (Fin n) (Fin n) F) = 0 := by
  ext i j
  simp [blowUpMatrix]

theorem blowUpMatrix_isToeplitz {F : Type} [Field F] {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (T : Matrix (Fin n) (Fin n) F) (hT : IsToeplitz T) :
    IsToeplitz (blowUpMatrix k hk T) := by
  have hk0 : 0 < k := by omega
  intro i₁ j₁ i₂ j₂ hij
  have hi1 := Nat.div_add_mod i₁.1 k
  have hj1 := Nat.div_add_mod j₁.1 k
  have hi2 := Nat.div_add_mod i₂.1 k
  have hj2 := Nat.div_add_mod j₂.1 k
  have hri1 := Nat.mod_lt i₁.1 hk0
  have hrj1 := Nat.mod_lt j₁.1 hk0
  have hri2 := Nat.mod_lt i₂.1 hk0
  have hrj2 := Nat.mod_lt j₂.1 hk0
  simp only [blowUpMatrix]
  by_cases h1 : i₁.1 % k = j₁.1 % k
  · have hlin : k * (i₁.1 / k + j₂.1 / k) + j₂.1 % k = k * (i₂.1 / k + j₁.1 / k) + i₂.1 % k := by
      linarith
    have h2 : i₂.1 % k = j₂.1 % k := by
      have hm := congr_arg (· % k) hlin
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hrj2, Nat.mod_eq_of_lt hri2] at hm
      exact hm.symm
    have hq : i₁.1 / k + j₂.1 / k = i₂.1 / k + j₁.1 / k := by
      have : k * (i₁.1 / k + j₂.1 / k) = k * (i₂.1 / k + j₁.1 / k) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hk0 this
    rw [if_pos h1, if_pos h2]
    exact hT _ _ _ _ hq
  · have h2 : i₂.1 % k ≠ j₂.1 % k := by
      intro heq
      have hlin : k * (i₁.1 / k + j₂.1 / k) + i₁.1 % k = k * (i₂.1 / k + j₁.1 / k) + j₁.1 % k := by
        linarith
      have hm := congr_arg (· % k) hlin
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hri1, Nat.mod_eq_of_lt hrj1] at hm
      exact h1 hm
    rw [if_neg h1, if_neg h2]

theorem blowUpMatrix_not_isInClass {F : Type} [Field F] {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (T : Matrix (Fin n) (Fin n) F) (hnc : ¬ IsInClass T) :
    ¬ IsInClass (blowUpMatrix k hk T) := by
  have hk0 : 0 < k := by omega
  have heval : ∀ i j : Fin n,
      blowUpMatrix k hk T ⟨k * i.1, by nlinarith [i.2]⟩ ⟨k * j.1, by nlinarith [j.2]⟩ = T i j := by
    intro i j
    simp only [blowUpMatrix, Nat.mul_mod_right, ↓reduceIte]
    congr 1 <;> exact Fin.ext (Nat.mul_div_right _ hk0)
  rintro (hu | hl | ⟨θ, hθ⟩)
  · apply hnc; left
    intro i j hij
    rw [← heval i j]
    exact hu ⟨k * i.1, by nlinarith [i.2]⟩ ⟨k * j.1, by nlinarith [j.2]⟩ (by dsimp; nlinarith)
  · apply hnc; right; left
    intro i j hij
    rw [← heval i j]
    exact hl ⟨k * i.1, by nlinarith [i.2]⟩ ⟨k * j.1, by nlinarith [j.2]⟩ (by dsimp; nlinarith)
  · apply hnc; right; right
    refine ⟨θ, fun i j i' j' hij => ?_⟩
    rw [← heval i j, ← heval i' j']
    exact hθ ⟨k * i.1, by nlinarith [i.2]⟩ ⟨k * j.1, by nlinarith [j.2]⟩
      ⟨k * i'.1, by nlinarith [i'.2]⟩ ⟨k * j'.1, by nlinarith [j'.2]⟩ (by dsimp; nlinarith)

/-- **Claim 0 (Lemma F4, closure under multiples):** For any field `F` and `k ≥ 1`,
`n ∈ E3(F)` implies `k * n ∈ E3(F)`. -/
theorem inE3_mul (F : Type) [Field F] (n k : ℕ) (hk : 1 ≤ k) (hn : InE3 F n) :
    InE3 F (k * n) := by
  rcases hn with ⟨hn1, T, ⟨hT, hnc⟩, h3⟩
  refine ⟨by nlinarith, blowUpMatrix k hk T,
    ⟨blowUpMatrix_isToeplitz k hk T hT, blowUpMatrix_not_isInClass k hk T hnc⟩, ?_⟩
  rw [blowUpMatrix_mul, blowUpMatrix_mul, h3, blowUpMatrix_zero]

/-- Helper: every nilpotent `3 × 3` matrix over a field has `T^3 = 0`. -/
theorem nilpotent_cube_zero_of_fin_three {F : Type} [Field F]
    (T : Matrix (Fin 3) (Fin 3) F) (k : ℕ) (hk : T ^ k = 0) :
    T * T * T = 0 := by
  let f : (Fin 3 → F) →ₗ[F] (Fin 3 → F) := T.mulVecLin
  have hpow : ∀ m : ℕ, (T ^ m).mulVecLin = f ^ m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mulVecLin_one]
      rfl
    | succ m ih =>
      rw [pow_succ, pow_succ, Matrix.mulVecLin_mul, ih]
      rfl
  have hfk : f ^ k = 0 := by rw [← hpow k, hk, Matrix.mulVecLin_zero]
  let K : ℕ → Submodule F (Fin 3 → F) := fun m => LinearMap.ker (f ^ m)
  have hmono : ∀ m : ℕ, K m ≤ K (m + 1) := by
    intro m x hx
    change (f ^ (m + 1)) x = 0
    rw [pow_succ', Module.End.mul_apply, hx, map_zero]
  have hstab : ∀ m : ℕ, K m = K (m + 1) → ∀ j : ℕ, K (m + j) = K m := by
    intro m hm j
    induction j with
    | zero => simp
    | succ j ih =>
      apply le_antisymm
      · intro x hx
        have hx' : (f ^ (m + 1)) ((f ^ j) x) = 0 := by
          change (f ^ (m + j + 1)) x = 0 at hx
          have hcomp : (f ^ (m + 1)) ((f ^ j) x) = (f ^ (m + j + 1)) x := by
            rw [← Module.End.mul_apply, ← pow_add, show m + 1 + j = m + j + 1 by omega]
          rw [hcomp, hx]
        have hmem : (f ^ j) x ∈ K (m + 1) := hx'
        rw [← hm] at hmem
        have hmj : x ∈ K (m + j) := by
          change (f ^ (m + j)) x = 0
          have hcomp : (f ^ m) ((f ^ j) x) = (f ^ (m + j)) x := by
            rw [← Module.End.mul_apply, ← pow_add]
          rw [← hcomp]
          exact hmem
        rwa [ih] at hmj
      · rw [← ih]
        exact hmono (m + j)
  have hKtop : ∀ m : ℕ, k ≤ m → K m = ⊤ := by
    intro m hm
    rw [eq_top_iff]
    intro x _
    change (f ^ m) x = 0
    have heq : m = (m - k) + k := by omega
    rw [heq, pow_add, Module.End.mul_apply, hfk, LinearMap.zero_apply, map_zero]
  have hdle : ∀ m : ℕ, Module.finrank F (K m) ≤ 3 := fun m => by
    calc Module.finrank F (K m)
        ≤ Module.finrank F (Fin 3 → F) := Submodule.finrank_le (K m)
      _ = 3 := by simp
  have hd0 : Module.finrank F (K 0) = 0 := by
    have : K 0 = ⊥ := by
      change LinearMap.ker (1 : Module.End F (Fin 3 → F)) = ⊥
      exact LinearMap.ker_id
    rw [this, finrank_bot]
  have hdmono : ∀ m : ℕ, Module.finrank F (K m) ≤ Module.finrank F (K (m + 1)) := fun m =>
    Submodule.finrank_mono (hmono m)
  have hK3 : K 3 = ⊤ := by
    by_cases h3 : Module.finrank F (K 3) = 3
    · exact Submodule.eq_top_of_finrank_eq (by rw [h3]; simp)
    · have h1 : Module.finrank F (K 0) ≤ Module.finrank F (K 1) := hdmono 0
      have h2 : Module.finrank F (K 1) ≤ Module.finrank F (K 2) := hdmono 1
      have h3m : Module.finrank F (K 2) ≤ Module.finrank F (K 3) := hdmono 2
      have hle3 : Module.finrank F (K 3) ≤ 3 := hdle 3
      have hEq : ∃ m : ℕ, m ≤ 2 ∧ Module.finrank F (K m) = Module.finrank F (K (m + 1)) := by
        by_cases e0 : Module.finrank F (K 0) = Module.finrank F (K 1)
        · exact ⟨0, by omega, e0⟩
        · by_cases e1 : Module.finrank F (K 1) = Module.finrank F (K 2)
          · exact ⟨1, by omega, e1⟩
          · exact ⟨2, by omega, by change Module.finrank F (K 2) = Module.finrank F (K 3); omega⟩
      rcases hEq with ⟨m, hm2, hdm⟩
      have hKm : K m = K (m + 1) := Submodule.eq_of_le_of_finrank_eq (hmono m) hdm
      have hKmk : K (m + k) = K m := hstab m hKm k
      have hKmTop : K m = ⊤ := by rw [← hKmk]; exact hKtop (m + k) (by omega)
      have hleK3 : K m ≤ K 3 := by
        have hstep : ∀ a b : ℕ, a ≤ b → K a ≤ K b := by
          intro a b hab
          induction hab with
          | refl => exact le_rfl
          | step _ ih => exact ih.trans (hmono _)
        exact hstep m 3 (by omega)
      rw [hKmTop] at hleK3
      exact top_unique hleK3
  have hf3 : f ^ 3 = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ K 3 := by rw [hK3]; trivial
    exact hx
  have hT3 : T ^ 3 = 0 := by
    ext i j
    have h := congr_fun (congr_arg (fun g => g (Pi.single j 1)) hf3) i
    rw [← hpow 3] at h
    simpa [Matrix.mulVec_single] using h
  simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hT3

/-- **Claim 0 (Theorem N3(b)):** In characteristic `3`, every nilpotent `3 × 3` Toeplitz matrix
lies in a class (`IsInClass T`, yielding `3 ∉ E3(F)` via `not_inE3_three_char_three` /
`not_inE3_prime`). -/
theorem nilpotent_three_inClass_char_three
    (F : Type) [Field F] [CharP F 3]
    (T : Matrix (Fin 3) (Fin 3) F) (hT : IsToeplitz T) (hnil : ∃ k : ℕ, T ^ k = 0) :
    IsInClass T := by
  rcases hnil with ⟨k, hk⟩
  have h3 : T * T * T = 0 := nilpotent_cube_zero_of_fin_three T k hk
  have hc3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  set c := T 0 0
  set u1 := T 0 1
  set u2 := T 0 2
  set l1 := T 1 0
  set l2 := T 2 0
  have h11 : T 1 1 = c := hT 1 1 0 0 (by decide)
  have h22 : T 2 2 = c := hT 2 2 0 0 (by decide)
  have h12 : T 1 2 = u1 := hT 1 2 0 1 (by decide)
  have h21 : T 2 1 = l1 := hT 2 1 1 0 (by decide)
  have e01 : (T * T * T) 0 1 = 0 := by rw [h3]; rfl
  have e02 : (T * T * T) 0 2 = 0 := by rw [h3]; rfl
  have e10 : (T * T * T) 1 0 = 0 := by rw [h3]; rfl
  have e20 : (T * T * T) 2 0 = 0 := by rw [h3]; rfl
  simp only [Matrix.mul_apply, Fin.sum_univ_three, h11, h22, h12, h21] at e01 e02 e10 e20
  have hPu1 : (u2 * l2 - u1 * l1) * u1 = 0 := by
    linear_combination e01 - (c ^ 2 * u1 + c * u2 * l1 + u1 ^ 2 * l1) * hc3
  have hPu2 : (u2 * l2 - u1 * l1) * u2 = 0 := by
    linear_combination e02 - (c ^ 2 * u2 + c * u1 ^ 2 + u1 * u2 * l1) * hc3
  have hPl1 : (u2 * l2 - u1 * l1) * l1 = 0 := by
    linear_combination e10 - (c ^ 2 * l1 + c * u1 * l2 + u1 * l1 ^ 2) * hc3
  have hPl2 : (u2 * l2 - u1 * l1) * l2 = 0 := by
    linear_combination e20 - (c ^ 2 * l2 + c * l1 ^ 2 + u1 * l1 * l2) * hc3
  have hP : u2 * l2 - u1 * l1 = 0 := by
    by_contra hne
    have hu1 : u1 = 0 := (mul_eq_zero.mp hPu1).resolve_left hne
    have hu2 : u2 = 0 := (mul_eq_zero.mp hPu2).resolve_left hne
    have hl1 : l1 = 0 := (mul_eq_zero.mp hPl1).resolve_left hne
    have hl2 : l2 = 0 := (mul_eq_zero.mp hPl2).resolve_left hne
    apply hne
    simp [hu1, hu2, hl1, hl2]
  rw [isInClass_iff_minors_zero T hT]
  intro k₁ k₂
  fin_cases k₁ <;> fin_cases k₂
  · rfl
  · change l1 * u1 = l2 * u2; linear_combination -hP
  · change l2 * u2 = l1 * u1; linear_combination hP
  · rfl

/-- Corollary of Theorem N3(b): `3 ∉ E3(F)` in characteristic `3`. -/
theorem not_inE3_three_char_three (F : Type) [Field F] [CharP F 3] : ¬ InE3 F 3 := by
  rintro ⟨_, T, ⟨hT, hnc⟩, h3⟩
  have hpow : T ^ 3 = 0 := by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using h3
  exact hnc (nilpotent_three_inClass_char_three F T hT ⟨3, hpow⟩)

/-- Helper: any matrix defined as a function of `i - j` is Toeplitz. -/
theorem isToeplitz_of_sub {F : Type} {n : ℕ} (c : ℤ → F) :
    IsToeplitz (fun i j : Fin n => c ((i.1 : ℤ) - (j.1 : ℤ))) := by
  intro i₁ j₁ i₂ j₂ hij
  dsimp only
  have : (i₁.1 : ℤ) - (j₁.1 : ℤ) = (i₂.1 : ℤ) - (j₂.1 : ℤ) := by omega
  rw [this]

/-- Helper: in characteristic `p ≥ 5` (more generally `(6 : F) ≠ 0`), `3 ∈ E3(F)` via
`T0 = [[0, 1, 1], [2, 0, 1], [-4, 2, 0]]`. -/
theorem inE3_three_of_six_ne_zero (F : Type) [Field F] (h6 : (6 : F) ≠ 0) : InE3 F 3 := by
  let sym : ℤ → F := fun d =>
    if d = -2 then 1 else if d = -1 then 1 else if d = 1 then 2 else if d = 2 then -4 else 0
  let T : Matrix (Fin 3) (Fin 3) F := fun i j => sym ((i.1 : ℤ) - (j.1 : ℤ))
  have hT : IsToeplitz T := isToeplitz_of_sub sym
  have hnc : ¬ IsInClass T := by
    rw [isInClass_iff_minors_zero T hT]
    intro hmin
    have hm := hmin 0 1
    simp only [T, sym, Fin.val_succ, Fin.val_rev, Fin.val_zero] at hm
    norm_num at hm
    apply h6
    linear_combination hm
  have h3 : T * T * T = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [T, sym] <;> ring
  exact ⟨by omega, T, ⟨hT, hnc⟩, h3⟩

/-- **Claim 0 (Theorem C4(b), existence direction):** Over any field `F` of characteristic `≠ 2`
in which `-1` is a square, `4 ∈ E3(F)`. -/
theorem inE3_four_of_exists_sq_neg_one
    (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (hi : ∃ i : F, i ^ 2 = -1) :
    InE3 F 4 := by
  rcases hi with ⟨i, hi⟩
  by_cases h5 : (5 : F) = 0
  · let sym : ℤ → F := fun d =>
      if d = -2 then 1 else if d = -1 then 1 else if d = 1 then -1 else if d = 2 then -1 else 0
    let T : Matrix (Fin 4) (Fin 4) F := fun r c => sym ((r.1 : ℤ) - (c.1 : ℤ))
    have hT : IsToeplitz T := isToeplitz_of_sub sym
    have hnc : ¬ IsInClass T := by
      rw [isInClass_iff_minors_zero T hT]
      intro hmin
      have hm := hmin 0 1
      simp only [T, sym, Fin.val_succ, Fin.val_rev, Fin.val_zero] at hm
      norm_num at hm
    have h3 : T * T * T = 0 := by
      ext r c
      simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
      fin_cases r <;> fin_cases c <;> simp [T, sym] <;>
        (ring_nf; simp [h5])
    exact ⟨by omega, T, ⟨hT, hnc⟩, h3⟩
  · let u1 : F := 4 - 2 * i
    let u2 : F := 2
    let u3 : F := 1
    let l1 : F := 44 + 8 * i
    let l2 : F := -56 - 192 * i
    let l3 : F := -352 + 936 * i
    let sym : ℤ → F := fun d =>
      if d = -3 then u3 else if d = -2 then u2 else if d = -1 then u1
      else if d = 1 then l1 else if d = 2 then l2 else if d = 3 then l3 else 0
    let T : Matrix (Fin 4) (Fin 4) F := fun r c => sym ((r.1 : ℤ) - (c.1 : ℤ))
    have hT : IsToeplitz T := isToeplitz_of_sub sym
    have hnc : ¬ IsInClass T := by
      rw [isInClass_iff_minors_zero T hT]
      intro hmin
      have hm := hmin 0 1
      simp only [T, sym, Fin.val_succ, Fin.val_rev, Fin.val_zero] at hm
      norm_num at hm
      have hm' : l1 * u2 = l2 * u3 := by simpa [u2, u3] using hm
      have hnorm : (l1 * u2 - l2 * u3) * (144 - 208 * i) = (2 : F) ^ 9 * (5 : F) ^ 3 := by
        simp only [l1, l2, u2, u3]
        linear_combination -43264 * hi
      have hzero : (2 : F) ^ 9 * (5 : F) ^ 3 = 0 := by
        rw [← hnorm, sub_eq_zero.mpr hm', zero_mul]
      have hne : (2 : F) ^ 9 * (5 : F) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 9 h2) (pow_ne_zero 3 h5)
      exact hne hzero
    have h3 : T * T * T = 0 := by
      have hi2 : i ^ 2 = -1 := hi
      have hi3 : i ^ 3 = -i := by linear_combination i * hi
      ext r c
      simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
      fin_cases r <;> fin_cases c <;>
        simp [T, sym, u1, u2, u3, l1, l2, l3] <;>
        (ring_nf; simp only [hi2, hi3]; ring)
    exact ⟨by omega, T, ⟨hT, hnc⟩, h3⟩

end ToeplitzCubeZeroE3
