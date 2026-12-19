/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.Linarith
public import ToeplitzCubeZeroE3.Basic
public import ToeplitzCubeZeroE3.Defs
public import ToeplitzCubeZeroE3.Families
public import ToeplitzCubeZeroE3.NoGo
public import ToeplitzCubeZeroE3.TheoremR

/-!
# Assembly: Proposition L0 and Claim 5 (`ToeplitzCubeZeroE3.Assembly`)

Combines the prerequisites, comb family, rank-two families, Theorem R and the non-existence
theorems of `ToeplitzCubeZeroE3.NoGo` to prove:
- `prop_L0` (Proposition L0 parts (a)–(c))
- `e3_existence_ge_five` (Claim 5 existence half for `p ≥ 5`: every `n ≥ 3` outside `{p, 2p}`)
- `e3_existence_char_three` (Claim 5 existence half and `n ≤ 3` exclusions for `p = 3`:
  `1, 2, 3 ∉ E3(F)` and every `n ≥ 3` outside `{3, 6, 9}` lies in `E3(F)`)
- `e3_spectrum_ge_five` (Claim 5 for `p ≥ 5`: `E3(F)` is `{n ≥ 3}` without `p, 2p`)
- `e3_spectrum_char_three` (Claim 5 for `p = 3`: `E3(F)` is `{n ≥ 3}` without `3, 6, 9`)
-/

@[expose] public section

namespace ToeplitzCubeZeroE3

/-- Helper: factor a positive integer `n` as `p ^ a * m` with `p ∤ m`. -/
theorem factor_prime_pow {p : ℕ} (hp : Nat.Prime p) {n : ℕ} (hn : 1 ≤ n) :
    ∃ a m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧ n = p ^ a * m := by
  have hn0 : n ≠ 0 := by omega
  set a : ℕ := n.factorization p
  have hpow_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
  rcases hpow_dvd with ⟨m, hm⟩
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    exact hn0 hm
  have hndvd : ¬ p ∣ m := by
    intro hd
    have hsucc : p ^ (a + 1) ∣ n := by
      rcases hd with ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      rw [hm, pow_succ]; ring
    have hle : a + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hsucc
    omega
  exact ⟨a, m, hm1, hndvd, hm⟩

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
  have hprime : Nat.Prime p := Fact.out
  have h2ne : (2 : F) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h4 : InE3 F 4 := by
    rcases IsAlgClosed.exists_pow_nat_eq (-1 : F) (by decide : 0 < 2) with ⟨i, hi⟩
    exact inE3_four_of_exists_sq_neg_one F h2ne ⟨i, hi⟩
  refine ⟨⟨?_, ?_, not_inE3_one_two F⟩, ?_, ?_⟩
  · intro n hn hndvd
    exact inE3_of_not_dvd F p hp n hn hndvd
  · intro n hn1 hdvd hnp hn2p hnp2
    rcases factor_prime_pow hprime hn1 with ⟨a, m, hm1, hndvd, rfl⟩
    have ha1 : 1 ≤ a := by
      by_contra ha0
      have : a = 0 := by omega
      rw [this, pow_zero, one_mul] at hdvd
      exact hndvd hdvd
    by_cases hm3 : 3 ≤ m
    · have hmE3 : InE3 F m := inE3_of_not_dvd F p hp m hm3 hndvd
      exact inE3_mul F m (p ^ a) (Nat.one_le_pow a p (by omega)) hmE3
    · have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with rfl | rfl
      · -- m = 1: n = p ^ a, and a ≠ 1, 2 since n ≠ p, p * p, so a ≥ 3
        have ha3 : 3 ≤ a := by
          by_contra hlt
          have ha12 : a = 1 ∨ a = 2 := by omega
          rcases ha12 with rfl | rfl
          · exact hnp (by simp)
          · exact hnp2 (by ring)
        have hcomb : 2 * p * p ≤ p ^ a * 1 + p := by
          have hp3 : p ^ 3 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha3
          have hsq : 2 * p * p ≤ p ^ 3 + p := by
            have : p ^ 3 = p * p * p := by ring
            nlinarith
          linarith
        exact (inE3_of_comb_ge F p hp (p ^ a * 1) hcomb).2.2
      · -- m = 2: n = p ^ a * 2, and a ≠ 1 since n ≠ 2 * p, so a ≥ 2
        have ha2 : 2 ≤ a := by
          by_contra hlt
          have : a = 1 := by omega
          subst this
          exact hn2p (by ring)
        have hcomb : 2 * p * p ≤ p ^ a * 2 + p := by
          have hp2 : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha2
          have : p ^ 2 = p * p := by ring
          nlinarith
        exact (inE3_of_comb_ge F p hp (p ^ a * 2) hcomb).2.2
  · intro hp5
    have h6ne : (6 : F) ≠ 0 := by
      intro h
      have hd : p ∣ 6 := (CharP.cast_eq_zero_iff F p 6).mp h
      have hle := Nat.le_of_dvd (by decide) hd
      have h56 : p = 5 ∨ p = 6 := by omega
      rcases h56 with rfl | rfl
      · exact absurd hd (by decide)
      · exact absurd hprime (by decide)
    exact ⟨inE3_three_of_six_ne_zero F h6ne, h4⟩
  · intro hp3
    subst hp3
    exact ⟨not_inE3_three_char_three F, h4, inE3_of_not_dvd F 3 (by decide) 5 (by decide) (by decide)⟩

/-- **Claim 5 (Existence half, `p ≥ 5`):** For every algebraically closed field `F` of prime
characteristic `p ≥ 5`, every integer `n ≥ 3` outside `{p, 2p}` lies in `E3(F)`. -/
theorem e3_existence_ge_five
    (F : Type) [Field F] [IsAlgClosed F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 5 ≤ p)
    (n : ℕ) (hn : 3 ≤ n) (hnp : n ≠ p) (hn2p : n ≠ 2 * p) :
    InE3 F n := by
  have hL0 := (prop_L0 F p (by omega)).1
  by_cases hdvd : p ∣ n
  · by_cases hp2 : n = p * p
    · rw [hp2, show p * p = 1 * p ^ 2 by ring]
      exact inE3_prime_pow_mul F p hp 2 1 (by decide) (by decide)
    · exact hL0.2.1 n (by omega) hdvd hnp hn2p hp2
  · exact hL0.1 n hn hdvd

/-- **Claim 5 (Existence half and `n ≤ 3` exclusions, `p = 3`):** For every algebraically closed
field `F` of characteristic `3`, `1, 2, 3 ∉ E3(F)` and every `n ≥ 3` outside `{3, 6, 9}` lies in
`E3(F)`. -/
theorem e3_existence_char_three
    (F : Type) [Field F] [IsAlgClosed F] [CharP F 3] :
    ¬ InE3 F 1 ∧ ¬ InE3 F 2 ∧ ¬ InE3 F 3 ∧
    ∀ n : ℕ, 3 ≤ n → n ≠ 3 → n ≠ 6 → n ≠ 9 → InE3 F n := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hL0 := (prop_L0 F 3 (by decide)).1
  refine ⟨hL0.2.2.1, hL0.2.2.2, not_inE3_three_char_three F, fun n hn h3 h6 h9 => ?_⟩
  by_cases hdvd : 3 ∣ n
  · exact hL0.2.1 n (by omega) hdvd h3 (by omega) (by omega)
  · exact hL0.1 n hn hdvd

/-- **Claim 5 (`p ≥ 5`):** For every algebraically closed field `F` of prime characteristic
`p ≥ 5`, `E3(F)` consists of exactly the integers `n ≥ 3` other than `p` and `2p`. -/
theorem e3_spectrum_ge_five
    (F : Type) [Field F] [IsAlgClosed F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp : 5 ≤ p) (n : ℕ) :
    InE3 F n ↔ 3 ≤ n ∧ n ≠ p ∧ n ≠ 2 * p := by
  have hprime : Nat.Prime p := Fact.out
  constructor
  · intro h
    have h1 : n ≠ 1 := by
      rintro rfl
      exact (not_inE3_one_two F).1 h
    have h2 : n ≠ 2 := by
      rintro rfl
      exact (not_inE3_one_two F).2 h
    have hpos := h.1
    refine ⟨by omega, ?_, ?_⟩
    · intro hn
      exact not_inE3_prime F p (hn ▸ h)
    · intro hn
      exact not_inE3_two_mul_prime F p (by omega) (hn ▸ h)
  · rintro ⟨h3, hnp, hn2p⟩
    exact e3_existence_ge_five F p hp n h3 hnp hn2p

/-- **Claim 5 (`p = 3`):** For every algebraically closed field `F` of characteristic `3`, `E3(F)`
consists of exactly the integers `n ≥ 3` other than `3`, `6` and `9`. -/
theorem e3_spectrum_char_three
    (F : Type) [Field F] [IsAlgClosed F] [CharP F 3] (n : ℕ) :
    InE3 F n ↔ 3 ≤ n ∧ n ≠ 3 ∧ n ≠ 6 ∧ n ≠ 9 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · intro h
    have h1 : n ≠ 1 := by
      rintro rfl
      exact (not_inE3_one_two F).1 h
    have h2 : n ≠ 2 := by
      rintro rfl
      exact (not_inE3_one_two F).2 h
    have hpos := h.1
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rintro rfl
      exact not_inE3_prime F 3 h
    · rintro rfl
      exact not_inE3_two_mul_prime F 3 le_rfl h
    · rintro rfl
      exact not_inE3_nine_char_three F h
  · rintro ⟨h3, hn3, hn6, hn9⟩
    exact (e3_existence_char_three F).2.2.2 n h3 hn3 hn6 hn9

end ToeplitzCubeZeroE3
