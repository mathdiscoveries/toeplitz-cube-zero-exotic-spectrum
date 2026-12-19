/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Apolarity for a linear functional on polynomials (`ToeplitzCubeZeroE3.Apolar`)

A Toeplitz matrix is encoded by a linear functional `lam` on `F[X]`. This file proves the
polynomial facts used by the non-existence theorems:
- degree-bounded Bezout (`sylvester_surjective`);
- the endomorphism `catMap` and its orthogonality (`mem_range_of_orth`);
- rank bounds from cube-zero (`rank_bounds`);
- the minimal generator of the annihilator (`exists_generator`);
- the Wronskian lemma for small degrees (`proportional_of_wronskian`);
- the minimal two-term relation and the obstructions at infinity and at a point
  (`exists_minimal_solution`, `infinity_obstruction`, `point_obstruction`);
- the Wronskian constraint for `n ≤ 2p` and for `n = 9`, `p = 3`
  (`wronskianRigid_of_le_two_mul`, `wronskianRigid_nine`);
- the resulting dichotomy for cube-zero functionals under `1 ≤ n`, `(n : F) = 0`,
  `SplitsInPowers F n`, and `WronskianRigid F n` (`core_dichotomy`).
-/

@[expose] public section

namespace ToeplitzCubeZeroE3

open Polynomial

variable {F : Type} [Field F]

/-! ### Degree bookkeeping -/

theorem mem_degreeLT_of_natDegree_lt {f : F[X]} {m : ℕ} (h : f.natDegree < m) :
    f ∈ degreeLT F m := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact mem_degreeLT.2 ((natDegree_lt_iff_degree_lt hf).1 h)

theorem natDegree_lt_of_mem_degreeLT {f : F[X]} {m : ℕ} (hm : 0 < m) (h : f ∈ degreeLT F m) :
    f.natDegree < m := by
  rcases eq_or_ne f 0 with rfl | hf
  · simpa using hm
  · exact (natDegree_lt_iff_degree_lt hf).2 (mem_degreeLT.1 h)

theorem mul_mem_degreeLT {f h : F[X]} {a b m : ℕ} (hf : f.natDegree ≤ a) (hh : h ∈ degreeLT F b)
    (hab : a + b ≤ m) : f * h ∈ degreeLT F m := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  rcases eq_or_ne f 0 with rfl | f0
  · simp
  have h1 : h.natDegree < b := (natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 hh)
  apply mem_degreeLT_of_natDegree_lt
  have := natDegree_mul_le (p := f) (q := h)
  omega

/-- If `f * v` has degree `< m` and `f` has degree exactly `r`, then `v` has degree `< m - r`. -/
theorem mem_degreeLT_of_mul {f v : F[X]} {m : ℕ} (hf : f ≠ 0) (h : f * v ∈ degreeLT F m) :
    v ∈ degreeLT F (m - f.natDegree) := by
  rcases eq_or_ne v 0 with rfl | v0
  · simp
  have h1 : (f * v).natDegree < m :=
    (natDegree_lt_iff_degree_lt (mul_ne_zero hf v0)).2 (mem_degreeLT.1 h)
  rw [natDegree_mul hf v0] at h1
  apply mem_degreeLT_of_natDegree_lt
  omega

/-! ### Degree-bounded Bezout -/

/-- If `Q, R` are coprime, `deg Q ≤ θ`, and `θ + deg R ≤ N`, every polynomial of degree `< N` is
`Q * u + R * v` with `deg u < N - θ` and `deg v < N - deg R`. -/
theorem sylvester_surjective {Q R : F[X]} (hcop : IsCoprime Q R) (hR : R ≠ 0) {θ N : ℕ}
    (hQ : Q.natDegree ≤ θ) (hN : θ + R.natDegree ≤ N) {h : F[X]} (hh : h ∈ degreeLT F N) :
    ∃ u ∈ degreeLT F (N - θ), ∃ v ∈ degreeLT F (N - R.natDegree), Q * u + R * v = h := by
  obtain ⟨a, b, hab⟩ := hcop
  have hu : (h * a) % R ∈ degreeLT F R.natDegree := by
    rw [mem_degreeLT, ← degree_eq_natDegree hR]
    exact EuclideanDomain.mod_lt _ hR
  have heq : Q * ((h * a) % R) + R * (h * b + Q * ((h * a) / R)) = h := by
    have hdiv := EuclideanDomain.div_add_mod (h * a) R
    linear_combination Q * hdiv + h * hab
  refine ⟨(h * a) % R, degreeLT_mono (by omega) hu, h * b + Q * ((h * a) / R), ?_, heq⟩
  apply mem_degreeLT_of_mul hR
  have h1 : R * (h * b + Q * ((h * a) / R)) = h - Q * ((h * a) % R) := by
    linear_combination heq
  rw [h1]
  exact Submodule.sub_mem _ hh (mul_mem_degreeLT hQ hu hN)

/-! ### The endomorphism attached to a functional -/

/-- The endomorphism `f ↦ ∑_{j < n} lam (X^(n-1-j) * f) X^j`. On polynomials of degree `< n` it is
the Toeplitz matrix of `lam` in the reversed monomial basis. -/
noncomputable def catMap (n : ℕ) (lam : F[X] →ₗ[F] F) : F[X] →ₗ[F] F[X] :=
  ∑ j ∈ Finset.range n,
    (monomial j).comp (lam.comp (LinearMap.mulLeft F (X ^ (n - 1 - j) : F[X])))

theorem catMap_apply (n : ℕ) (lam : F[X] →ₗ[F] F) (f : F[X]) :
    catMap n lam f = ∑ j ∈ Finset.range n, monomial j (lam (X ^ (n - 1 - j) * f)) := by
  simp [catMap, LinearMap.sum_apply]

theorem coeff_catMap (n : ℕ) (lam : F[X] →ₗ[F] F) (f : F[X]) (m : ℕ) :
    (catMap n lam f).coeff m = if m < n then lam (X ^ (n - 1 - m) * f) else 0 := by
  rw [catMap_apply, finsetSum_coeff]
  simp [coeff_monomial]

theorem catMap_mem (n : ℕ) (lam : F[X] →ₗ[F] F) (f : F[X]) :
    catMap n lam f ∈ degreeLT F n := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_catMap, ite_eq_right (by omega)]

/-- Expansion of `lam (f * h)` along the coefficients of `h`. -/
theorem lam_mul_eq_sum (n : ℕ) (lam : F[X] →ₗ[F] F) (f : F[X]) {h : F[X]}
    (hh : h ∈ degreeLT F n) :
    lam (f * h) = ∑ i ∈ Finset.range n, h.coeff i * lam (X ^ i * f) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : h = 0 := by
      rw [mem_degreeLT] at hh
      simpa using hh
    simp [h0]
  conv_lhs => rw [h.as_sum_range' n (natDegree_lt_of_mem_degreeLT hn hh)]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : f * monomial i (h.coeff i) = h.coeff i • (X ^ i * f) := by
    rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    ring
  rw [hterm, map_smul, smul_eq_mul]

/-- The pairing identity: the coefficient of `X^(n-1)` in `catMap f * h` is `lam (f * h)`. -/
theorem coeff_catMap_mul {n : ℕ} (hn : 1 ≤ n) (lam : F[X] →ₗ[F] F) (f : F[X]) {h : F[X]}
    (hh : h ∈ degreeLT F n) :
    (catMap n lam f * h).coeff (n - 1) = lam (f * h) := by
  rw [lam_mul_eq_sum n lam f hh, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => h.coeff i * (catMap n lam f).coeff j),
    Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [coeff_catMap, ite_eq_left (by omega)]
  congr 4
  omega

/-- `catMap f = 0` exactly when `lam` kills `f * h` for all `h` of degree `< n`. -/
theorem catMap_eq_zero_iff {n : ℕ} (lam : F[X] →ₗ[F] F) (f : F[X]) :
    catMap n lam f = 0 ↔ ∀ h ∈ degreeLT F n, lam (f * h) = 0 := by
  constructor
  · intro h0 h hh
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [lam_mul_eq_sum 0 lam f hh]; simp
    · rw [← coeff_catMap_mul hn lam f hh, h0]; simp
  · intro h0
    ext m
    rw [coeff_catMap, coeff_zero]
    split_ifs with hm
    · rw [mul_comm]
      apply h0
      rw [mem_degreeLT, degree_X_pow]
      exact_mod_cast (by omega : n - 1 - m < n)
    · rfl

theorem coeff_catMap_symm {n : ℕ} (hn : 1 ≤ n) (lam : F[X] →ₗ[F] F) {f h : F[X]}
    (hf : f ∈ degreeLT F n) (hh : h ∈ degreeLT F n) :
    (catMap n lam f * h).coeff (n - 1) = (f * catMap n lam h).coeff (n - 1) := by
  rw [coeff_catMap_mul hn lam f hh, mul_comm f (catMap n lam h), coeff_catMap_mul hn lam h hf,
    mul_comm]

/-- Cube-zero makes `lam` vanish on products of two elements of the range. -/
theorem lam_range_mul_range {n : ℕ} (hn : 1 ≤ n) (lam : F[X] →ₗ[F] F)
    (h3 : ∀ f ∈ degreeLT F n, catMap n lam (catMap n lam (catMap n lam f)) = 0)
    {a b : F[X]} (ha : a ∈ degreeLT F n) (hb : b ∈ degreeLT F n) :
    lam (catMap n lam a * catMap n lam b) = 0 := by
  rw [← coeff_catMap_mul hn lam _ (catMap_mem n lam b),
    ← coeff_catMap_symm hn lam (catMap_mem n lam _) hb, h3 a ha]
  simp

/-- Double annihilator: a polynomial of degree `< n` orthogonal to the kernel is in the range. -/
theorem mem_range_of_orth {n : ℕ} (hn : 1 ≤ n) (lam : F[X] →ₗ[F] F) {f : F[X]}
    (hf : f ∈ degreeLT F n)
    (horth : ∀ h ∈ degreeLT F n, catMap n lam h = 0 → (f * h).coeff (n - 1) = 0) :
    ∃ a ∈ degreeLT F n, catMap n lam a = f := by
  by_contra hcon
  have hnot : f ∉ (degreeLT F n).map (catMap n lam) := by
    rintro ⟨a, ha, rfl⟩
    exact hcon ⟨a, ha, rfl⟩
  obtain ⟨φ, hφf, hφ⟩ := Submodule.exists_le_ker_of_notMem hnot
  -- `φ` on degree `< n` is the pairing with `h := ∑_{j<n} φ(X^(n-1-j)) X^j`
  set h : F[X] := ∑ j ∈ Finset.range n, monomial j (φ (X ^ (n - 1 - j))) with hh_def
  have hcoeff : ∀ m, h.coeff m = if m < n then φ (X ^ (n - 1 - m)) else 0 := by
    intro m
    rw [hh_def, finsetSum_coeff]
    simp [coeff_monomial]
  have hhmem : h ∈ degreeLT F n := by
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]
    intro m hm
    rw [hcoeff, ite_eq_right (by omega)]
  have hrep : ∀ w ∈ degreeLT F n, (w * h).coeff (n - 1) = φ w := by
    intro w hw
    conv_rhs => rw [w.as_sum_range' n (natDegree_lt_of_mem_degreeLT (by omega) hw)]
    rw [map_sum, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => w.coeff i * h.coeff j),
      Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [hcoeff, ite_eq_left (by omega), show n - 1 - (n - 1 - i) = i by omega, ← smul_eq_mul,
      ← map_smul, smul_eq_C_mul, C_mul_X_pow_eq_monomial]
  have hker : catMap n lam h = 0 := by
    rw [catMap_eq_zero_iff]
    intro a ha
    rw [mul_comm, ← coeff_catMap_mul hn lam a hhmem, hrep _ (catMap_mem n lam a)]
    exact hφ ⟨a, ha, rfl⟩
  exact hφf (by rw [← hrep f hf]; exact horth h hhmem hker)

/-! ### Rank bounds -/

/-- Rank-nullity for the restriction of a linear map to a finite-dimensional submodule. -/
theorem finrank_map_add_finrank_inf_ker {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (U : Submodule F V) [FiniteDimensional F U] :
    Module.finrank F (U.map f) + Module.finrank F (U ⊓ LinearMap.ker f : Submodule F V) =
      Module.finrank F U := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.comp U.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h
  rw [← h, ← Submodule.map_comap_subtype,
    ← (Submodule.equivMapOfInjective U.subtype U.injective_subtype _).finrank_eq]

theorem finiteDimensional_degreeLT (n : ℕ) : FiniteDimensional F (degreeLT F n) :=
  Module.Finite.equiv (degreeLTEquiv F n).symm

theorem finrank_degreeLT_eq (n : ℕ) : Module.finrank F (degreeLT F n) = n := by
  rw [(degreeLTEquiv F n).finrank_eq, Module.finrank_fin_fun]

/-- Rank bounds for a cube-zero `catMap`: with `R` the range and `I` the kernel,
`dim R + dim I = n`, `dim R ≤ 2 dim (R ∩ I)` and `dim (R ∩ I) ≤ dim I`. -/
theorem rank_bounds {n : ℕ} (lam : F[X] →ₗ[F] F)
    (h3 : ∀ f ∈ degreeLT F n, catMap n lam (catMap n lam (catMap n lam f)) = 0) :
    Module.finrank F ((degreeLT F n).map (catMap n lam)) +
        Module.finrank F (degreeLT F n ⊓ LinearMap.ker (catMap n lam) : Submodule F F[X]) = n ∧
      Module.finrank F ((degreeLT F n).map (catMap n lam)) ≤
        2 * Module.finrank F ((degreeLT F n).map (catMap n lam) ⊓
          LinearMap.ker (catMap n lam) : Submodule F F[X]) ∧
      Module.finrank F ((degreeLT F n).map (catMap n lam) ⊓
          LinearMap.ker (catMap n lam) : Submodule F F[X]) ≤
        Module.finrank F (degreeLT F n ⊓ LinearMap.ker (catMap n lam) : Submodule F F[X]) := by
  have := finiteDimensional_degreeLT (F := F) n
  have hle : (degreeLT F n).map (catMap n lam) ≤ degreeLT F n := by
    rintro _ ⟨a, _, rfl⟩
    exact catMap_mem n lam a
  have h1 := finrank_map_add_finrank_inf_ker (catMap n lam) (degreeLT F n)
  have h2 := finrank_map_add_finrank_inf_ker (catMap n lam) ((degreeLT F n).map (catMap n lam))
  rw [finrank_degreeLT_eq] at h1
  have h4 : ((degreeLT F n).map (catMap n lam)).map (catMap n lam) ≤
      (degreeLT F n).map (catMap n lam) ⊓ LinearMap.ker (catMap n lam) := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨⟨catMap n lam a, catMap_mem n lam a, rfl⟩, h3 a ha⟩
  have h5 := Submodule.finrank_mono h4
  have h6 := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker (catMap n lam)) hle)
  refine ⟨h1, ?_, h6⟩
  omega

/-! ### The minimal generator of the annihilator -/

theorem exists_gcd_factor {g f : F[X]} (hg : g ≠ 0) :
    ∃ G g' f' : F[X], g = G * g' ∧ f = G * f' ∧ IsCoprime g' f' := by
  classical
  obtain ⟨g', hg'⟩ := EuclideanDomain.gcd_dvd_left g f
  obtain ⟨f', hf'⟩ := EuclideanDomain.gcd_dvd_right g f
  have hG : EuclideanDomain.gcd g f ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hg'
    exact hg hg'
  refine ⟨_, g', f', hg', hf', EuclideanDomain.gcdA g f, EuclideanDomain.gcdB g f, ?_⟩
  apply mul_left_cancel₀ hG
  have h := EuclideanDomain.gcd_eq_gcd_ab g f
  linear_combination -h - EuclideanDomain.gcdA g f * hg' - EuclideanDomain.gcdB g f * hf'

/-- There are `k ≤ n - 1` and `g ≠ 0` with `deg g ≤ k` such that `lam` kills `g * h` for
`deg h ≤ 2n - 2 - k`, and every kernel element of degree `< n` is `g * u` with `deg u < n - k`. -/
theorem exists_generator {n : ℕ} (hn : 1 ≤ n) (lam : F[X] →ₗ[F] F)
    (hker : ∃ f ∈ degreeLT F n, f ≠ 0 ∧ catMap n lam f = 0) :
    ∃ (k : ℕ) (g : F[X]), g ≠ 0 ∧ g.natDegree ≤ k ∧ k ≤ n - 1 ∧
      (∀ h ∈ degreeLT F (2 * n - 1 - k), lam (g * h) = 0) ∧
      ∀ f ∈ degreeLT F n, catMap n lam f = 0 → ∃ u ∈ degreeLT F (n - k), f = g * u := by
  classical
  have hex : ∃ c : ℕ, ∃ f : F[X], f ≠ 0 ∧ f.natDegree ≤ c ∧
      ∀ h ∈ degreeLT F (2 * n - 1 - c), lam (f * h) = 0 := by
    obtain ⟨f, hf, hf0, hS⟩ := hker
    exact ⟨2 * n - 1 + f.natDegree, f, hf0, by omega, fun h hh => by
      rw [show 2 * n - 1 - (2 * n - 1 + f.natDegree) = 0 by omega, mem_degreeLT] at hh
      have h0 : h = 0 := by simpa using hh
      simp [h0]⟩
  have hkn : Nat.find hex ≤ n - 1 := by
    apply Nat.find_min' hex
    obtain ⟨f, hf, hf0, hS⟩ := hker
    have h1 := natDegree_lt_of_mem_degreeLT (by omega) hf
    refine ⟨f, hf0, by omega, fun h hh => ?_⟩
    rw [show 2 * n - 1 - (n - 1) = n by omega] at hh
    exact (catMap_eq_zero_iff lam f).1 hS h hh
  have hmin : ∀ c : ℕ, (∃ f : F[X], f ≠ 0 ∧ f.natDegree ≤ c ∧
      ∀ h ∈ degreeLT F (2 * n - 1 - c), lam (f * h) = 0) → Nat.find hex ≤ c :=
    fun c hc => Nat.find_min' hex hc
  obtain ⟨g, hg0, hgk, hgann⟩ := Nat.find_spec hex
  generalize Nat.find hex = k at hkn hmin hgk hgann
  refine ⟨k, g, hg0, hgk, hkn, hgann, fun f hf hS => ?_⟩
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨0, Submodule.zero_mem _, by simp⟩
  obtain ⟨G, g', f', hgG, hfG, hcop⟩ := exists_gcd_factor (f := f) hg0
  have hG0 : G ≠ 0 := by rintro rfl; exact hg0 (by rw [hgG, zero_mul])
  have hg'0 : g' ≠ 0 := by rintro rfl; exact hg0 (by rw [hgG, mul_zero])
  have hf'0 : f' ≠ 0 := by rintro rfl; exact hf0 (by rw [hfG, mul_zero])
  have hdg : g.natDegree = G.natDegree + g'.natDegree := by rw [hgG, natDegree_mul hG0 hg'0]
  have hdf : f.natDegree = G.natDegree + f'.natDegree := by rw [hfG, natDegree_mul hG0 hf'0]
  have hfn := natDegree_lt_of_mem_degreeLT (by omega) hf
  have hfann := (catMap_eq_zero_iff lam f).1 hS
  obtain ⟨c, hc⟩ : ∃ c, c = G.natDegree + min (k - g.natDegree) (n - 1 - f.natDegree) := ⟨_, rfl⟩
  have hkc : k ≤ c := by
    apply hmin
    refine ⟨G, hG0, by omega, fun h hh => ?_⟩
    have huv : ∃ u ∈ degreeLT F (2 * n - 1 - k), ∃ v ∈ degreeLT F n, g' * u + f' * v = h := by
      rcases le_total (k - g.natDegree) (n - 1 - f.natDegree) with hle | hle
      · obtain ⟨v, hv, u, hu, huv⟩ := sylvester_surjective hcop.symm hg'0
          (θ := n - 1 - c) (N := 2 * n - 1 - c) (by omega) (by omega) hh
        exact ⟨u, degreeLT_mono (by omega) hu, v, degreeLT_mono (by omega) hv, by
          rw [add_comm]; exact huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := sylvester_surjective hcop hf'0
          (θ := k - c) (N := 2 * n - 1 - c) (by omega) (by omega) hh
        exact ⟨u, degreeLT_mono (by omega) hu, v, degreeLT_mono (by omega) hv, huv⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := huv
    have hsplit : G * (g' * u + f' * v) = g * u + f * v := by
      linear_combination -u * hgG - v * hfG
    rw [hsplit, map_add, hgann u hu, hfann v hv, add_zero]
  have hg'd : g'.natDegree = 0 := by omega
  obtain ⟨a, ha⟩ := natDegree_eq_zero.1 hg'd
  have ha0 : a ≠ 0 := by rintro rfl; exact hg'0 (by rw [← ha, C_0])
  have haa : C a * C a⁻¹ = (1 : F[X]) := by rw [← C_mul, mul_inv_cancel₀ ha0, C_1]
  refine ⟨C a⁻¹ * f', mem_degreeLT_of_natDegree_lt ?_, ?_⟩
  · rw [natDegree_C_mul (inv_ne_zero ha0)]
    omega
  · rw [← ha] at hgG
    linear_combination hfG - C a⁻¹ * f' * hgG - G * f' * haa

/-! ### Wronskians in small degree -/

theorem coeff_X_mul_derivative (f : F[X]) (m : ℕ) :
    (X * derivative f).coeff m = f.coeff m * m := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem natDegree_X_mul_derivative_le (f : F[X]) :
    (X * derivative f).natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_X_mul_derivative, coeff_eq_zero_of_natDegree_lt hm, zero_mul]

/-- If the Wronskian of two nonzero polynomials vanishes, their degrees agree in `F`. -/
theorem natDegree_cast_eq_of_wronskian {A D : F[X]} (hA : A ≠ 0) (hD : D ≠ 0)
    (hW : wronskian A D = 0) : (A.natDegree : F) = (D.natDegree : F) := by
  have h1 : A * (X * derivative D) = (X * derivative A) * D := by
    rw [wronskian] at hW
    linear_combination X * hW
  have h2 : (A * (X * derivative D)).coeff (A.natDegree + D.natDegree) =
      ((X * derivative A) * D).coeff (A.natDegree + D.natDegree) := by rw [h1]
  rw [coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_X_mul_derivative_le D),
    coeff_mul_add_eq_of_natDegree_le (natDegree_X_mul_derivative_le A) le_rfl,
    coeff_X_mul_derivative, coeff_X_mul_derivative] at h2
  have hA' : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hA
  have hD' : D.coeff D.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hD
  apply mul_left_cancel₀ (mul_ne_zero hA' hD')
  linear_combination -h2

/-- Subtract a multiple of `A` from `B` to kill the coefficient at `deg A`. -/
theorem exists_sub_of_wronskian {A B : F[X]} (hA : A ≠ 0) (hW : wronskian A B = 0) :
    ∃ (κ : F) (D : F[X]), B = C κ * A + D ∧ D.coeff A.natDegree = 0 ∧ wronskian A D = 0 := by
  have hA' : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hA
  refine ⟨B.coeff A.natDegree / A.coeff A.natDegree,
    B - C (B.coeff A.natDegree / A.coeff A.natDegree) * A, by ring, ?_, ?_⟩
  · rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hA', sub_self]
  · rw [wronskian] at hW ⊢
    rw [derivative_sub, derivative_C_mul]
    linear_combination hW

/-- In characteristic `p`, two polynomials of degree `< p` with zero Wronskian are
proportional. -/
theorem proportional_of_wronskian {p : ℕ} [CharP F p] {A B : F[X]} (hA : A ≠ 0)
    (hAp : A.natDegree < p) (hBp : B.natDegree < p) (hW : wronskian A B = 0) :
    ∃ κ : F, B = C κ * A := by
  obtain ⟨κ, D, hB, hDa, hWD⟩ := exists_sub_of_wronskian hA hW
  refine ⟨κ, ?_⟩
  rcases eq_or_ne D 0 with rfl | hD
  · rw [hB, add_zero]
  exfalso
  have hDp : D.natDegree < p := by
    have hDeq : D = B - C κ * A := by rw [hB]; ring
    have h1 := natDegree_sub_le B (C κ * A)
    have h2 := natDegree_C_mul_le κ A
    rw [← hDeq] at h1
    omega
  have hcast := natDegree_cast_eq_of_wronskian hA hD hWD
  have heq : A.natDegree = D.natDegree := CharP.natCast_injOn_Iio F p hAp hDp hcast
  rw [heq] at hDa
  exact leadingCoeff_ne_zero.2 hD hDa

/-! ### Splitting at `X^n` and the minimal solution -/

theorem split_at (P : F[X]) (n : ℕ) :
    ∃ A B : F[X], P = B + X ^ n * A ∧ (∀ m, m < n → B.coeff m = P.coeff m) ∧
      (∀ m, n ≤ m → B.coeff m = 0) ∧ ∀ m, A.coeff m = P.coeff (m + n) := by
  have hmon : (X ^ n : F[X]).Monic := monic_X_pow n
  have hP := modByMonic_add_div P (X ^ n : F[X])
  have hBn : ∀ m, n ≤ m → (P %ₘ (X ^ n)).coeff m = 0 := by
    intro m hm
    apply coeff_eq_zero_of_degree_lt
    refine lt_of_lt_of_le (degree_modByMonic_lt P hmon) ?_
    rw [degree_X_pow]
    exact_mod_cast hm
  refine ⟨P /ₘ X ^ n, P %ₘ X ^ n, hP.symm, fun m hm => ?_, hBn, fun m => ?_⟩
  · conv_rhs => rw [← hP]
    rw [coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
  · conv_rhs => rw [← hP]
    rw [coeff_add, coeff_X_pow_mul, hBn (m + n) (by omega), zero_add]

theorem natDegree_add_le_of_coeff {A : F[X]} (hA : A ≠ 0) {c N : ℕ}
    (h : ∀ m, A.coeff m ≠ 0 → m + c ≤ N) : A.natDegree + c ≤ N :=
  h _ (leadingCoeff_ne_zero.2 hA)

theorem le_natDegree_of_dvd {g P : F[X]} (hP : P ≠ 0) (h : g ∣ P) :
    g.natDegree ≤ P.natDegree := natDegree_le_of_dvd h hP

/-- A subspace of dimension `d` contains a nonzero `f` with `d - 1` prescribed coefficients of
`g * f` equal to zero. -/
theorem exists_vanishing (V : Submodule F F[X]) [FiniteDimensional F V] (g : F[X])
    (hd : 1 ≤ Module.finrank F V) (s : Fin (Module.finrank F V - 1) → ℕ) :
    ∃ f ∈ V, f ≠ 0 ∧ ∀ i, (g * f).coeff (s i) = 0 := by
  let Φ : V →ₗ[F] (Fin (Module.finrank F V - 1) → F) :=
    LinearMap.pi fun i => (lcoeff F (s i)).comp ((LinearMap.mulLeft F g).comp V.subtype)
  have hlt : Module.finrank F (Fin (Module.finrank F V - 1) → F) < Module.finrank F V := by
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨⟨f, hfV⟩, hf, hf0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
  refine ⟨f, hfV, fun h => hf0 (Subtype.ext h), fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hf) i
  simpa [Φ] using this

/-- The minimal solution: a nonzero `u` with `g^2 u = B + X^n A`, where both `A` and `B` satisfy
the strong degree bounds and have zero Wronskian. -/
theorem exists_minimal_solution {n k : ℕ} {g : F[X]} (V : Submodule F F[X])
    [FiniteDimensional F V] (hg0 : g ≠ 0) (hgk : g.natDegree ≤ k) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (hkd : k ≤ 2 * Module.finrank F V) (hn0 : (n : F) = 0)
    (hV : ∀ f ∈ V, ∃ u ∈ degreeLT F (n - k), f = g * u)
    (hVc : ∀ f ∈ V, ∀ m, k ≤ m → m < n → (g * f).coeff m = 0) :
    ∃ u A B : F[X], u ≠ 0 ∧ g * (g * u) = B + X ^ n * A ∧
      (∀ m, B.coeff m ≠ 0 → m + Module.finrank F V ≤ k) ∧
      (∀ m, A.coeff m ≠ 0 → m + (k + Module.finrank F V) ≤ 2 * g.natDegree) ∧
      wronskian A B = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, d = Module.finrank F V := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = g.natDegree := ⟨_, rfl⟩
  -- basic bounds for every element of `V`
  have hbasic : ∀ f ∈ V, ∃ A B : F[X], g * f = B + X ^ n * A ∧
      (∀ m, B.coeff m = if m < k then (g * f).coeff m else 0) ∧
      (∀ m, A.coeff m = (g * f).coeff (m + n)) ∧
      (∀ m, A.coeff m ≠ 0 → m + (k + 1) ≤ 2 * δ) := by
    intro f hf
    obtain ⟨A, B, hP, hB1, hB2, hA⟩ := split_at (g * f) n
    refine ⟨A, B, hP, fun m => ?_, hA, fun m hm => ?_⟩
    · split_ifs with hmk
      · exact hB1 m (by omega)
      · rcases lt_or_ge m n with hmn | hmn
        · rw [hB1 m hmn, hVc f hf m (by omega) hmn]
        · exact hB2 m hmn
    · rw [hA] at hm
      obtain ⟨u, hu, hfu⟩ := hV f hf
      have h1 := le_natDegree_of_ne_zero hm
      have h2 := natDegree_lt_of_mem_degreeLT (by omega) hu
      have h3 := natDegree_mul_le (p := g) (q := f)
      have h4 := natDegree_mul_le (p := g) (q := u)
      rw [← hfu] at h4
      omega
  -- proportionality of two elements of `V`
  have hcross : ∀ f₁ ∈ V, ∀ f₂ ∈ V, ∀ A₁ B₁ A₂ B₂ : F[X],
      g * f₁ = B₁ + X ^ n * A₁ → g * f₂ = B₂ + X ^ n * A₂ →
      (∀ m, B₁.coeff m ≠ 0 → m + 1 ≤ k) → (∀ m, B₂.coeff m ≠ 0 → m + 1 ≤ k) →
      (∀ m, A₁.coeff m ≠ 0 → m + (k + 1) ≤ 2 * δ) →
      (∀ m, A₂.coeff m ≠ 0 → m + (k + 1) ≤ 2 * δ) → B₁ * A₂ = B₂ * A₁ := by
    intro f₁ hf₁ f₂ hf₂ A₁ B₁ A₂ B₂ h₁ h₂ hB₁ hB₂ hA₁ hA₂
    obtain ⟨u₁, -, hu₁⟩ := hV f₁ hf₁
    obtain ⟨u₂, -, hu₂⟩ := hV f₂ hf₂
    by_contra hne
    have hne' : B₁ * A₂ - B₂ * A₁ ≠ 0 := sub_ne_zero.2 hne
    have hdvd : g * g ∣ B₁ * A₂ - B₂ * A₁ := by
      refine ⟨u₁ * A₂ - u₂ * A₁, ?_⟩
      linear_combination -A₂ * h₁ + A₁ * h₂ + g * A₂ * hu₁ - g * A₁ * hu₂
    have hlow := le_natDegree_of_dvd hne' hdvd
    rw [natDegree_mul hg0 hg0, ← hδ] at hlow
    have hmulb : ∀ B A : F[X], (∀ m, B.coeff m ≠ 0 → m + 1 ≤ k) →
        (∀ m, A.coeff m ≠ 0 → m + (k + 1) ≤ 2 * δ) → (B * A).natDegree + 2 ≤ 2 * δ ∨
          B * A = 0 := by
      intro B A hB hA
      rcases eq_or_ne B 0 with rfl | hB0
      · right; simp
      rcases eq_or_ne A 0 with rfl | hA0
      · right; simp
      left
      have e1 := natDegree_add_le_of_coeff hB0 hB
      have e2 := natDegree_add_le_of_coeff hA0 hA
      rw [natDegree_mul hB0 hA0]
      omega
    have hsub := natDegree_sub_le (B₁ * A₂) (B₂ * A₁)
    rcases hmulb B₁ A₂ hB₁ hA₂ with h12 | h12 <;> rcases hmulb B₂ A₁ hB₂ hA₁ with h21 | h21
    · omega
    · rw [h21, natDegree_zero] at hsub
      rw [h21] at hlow
      omega
    · rw [h12, natDegree_zero] at hsub
      rw [h12] at hlow
      omega
    · exact hne (h12.trans h21.symm)
  -- the Wronskian of a good element vanishes
  have hwr : ∀ u A B : F[X], g * (g * u) = B + X ^ n * A →
      (∀ m, B.coeff m ≠ 0 → m + d ≤ k) →
      (∀ m, A.coeff m ≠ 0 → m + (k + d) ≤ 2 * δ) → wronskian A B = 0 := by
    intro u A B hP hB hA
    by_contra hW
    have hder : derivative (g * (g * u)) = derivative B + X ^ n * derivative A := by
      rw [hP, derivative_add, derivative_mul, derivative_X_pow, hn0]
      simp
    have hgW : g ∣ wronskian A B := by
      refine ⟨A * (derivative g * u + derivative (g * u)) - derivative A * (g * u), ?_⟩
      rw [derivative_mul] at hder
      rw [wronskian]
      linear_combination -A * hder + derivative A * hP
    have h1 := le_natDegree_of_dvd hW hgW
    have h2 := natDegree_wronskian_lt_add hW
    have hA0 : A ≠ 0 := by rintro rfl; exact hW (wronskian_zero_left B)
    have hB0 : B ≠ 0 := by rintro rfl; exact hW (wronskian_zero_right A)
    have e1 := natDegree_add_le_of_coeff hB0 hB
    have e2 := natDegree_add_le_of_coeff hA0 hA
    omega
  -- choose the two extremal elements
  obtain ⟨f₁, hf₁V, hf₁0, hf₁⟩ := exists_vanishing V g (by omega) fun i => k - 1 - i.1
  obtain ⟨f₂, hf₂V, hf₂0, hf₂⟩ := exists_vanishing V g (by omega) fun i =>
    n + (2 * δ - (k + 1) - i.1)
  obtain ⟨A₁, B₁, hP₁, hB₁, hA₁, hA₁'⟩ := hbasic f₁ hf₁V
  obtain ⟨A₂, B₂, hP₂, hB₂, hA₂, hA₂'⟩ := hbasic f₂ hf₂V
  have hB₁' : ∀ m, B₁.coeff m ≠ 0 → m + d ≤ k := by
    intro m hm
    by_contra hcon
    rw [hB₁] at hm
    split_ifs at hm with hmk
    · apply hm
      have := hf₁ ⟨k - 1 - m, by omega⟩
      rwa [show k - 1 - (k - 1 - m) = m by omega] at this
    · exact hm rfl
  have hA₂'' : ∀ m, A₂.coeff m ≠ 0 → m + (k + d) ≤ 2 * δ := by
    intro m hm
    by_contra hcon
    have hm1 := hA₂' m hm
    rw [hA₂] at hm
    apply hm
    have := hf₂ ⟨2 * δ - (k + 1) - m, by omega⟩
    rwa [show n + (2 * δ - (k + 1) - (2 * δ - (k + 1) - m)) = m + n by omega] at this
  have hlt : ∀ B f : F[X], (∀ m, B.coeff m = if m < k then (g * f).coeff m else 0) →
      ∀ m, B.coeff m ≠ 0 → m + 1 ≤ k := by
    intro B f hB m hm
    rw [hB] at hm
    split_ifs at hm with hmk
    · omega
    · exact absurd rfl hm
  have hx := hcross f₁ hf₁V f₂ hf₂V A₁ B₁ A₂ B₂ hP₁ hP₂ (hlt _ _ hB₁) (hlt _ _ hB₂) hA₁' hA₂'
  have hfin : ∀ f ∈ V, f ≠ 0 → ∀ A B : F[X], g * f = B + X ^ n * A →
      (∀ m, B.coeff m ≠ 0 → m + d ≤ k) →
      (∀ m, A.coeff m ≠ 0 → m + (k + d) ≤ 2 * δ) →
      ∃ u A B : F[X], u ≠ 0 ∧ g * (g * u) = B + X ^ n * A ∧
      (∀ m, B.coeff m ≠ 0 → m + Module.finrank F V ≤ k) ∧
      (∀ m, A.coeff m ≠ 0 → m + (k + Module.finrank F V) ≤ 2 * g.natDegree) ∧
      wronskian A B = 0 := by
    intro f hf hf0 A B hP hB hA
    obtain ⟨u, -, hu⟩ := hV f hf
    rw [hu] at hP
    refine ⟨u, A, B, ?_, hP, ?_, ?_, hwr u A B hP hB hA⟩
    · rintro rfl
      exact hf0 (by rw [hu, mul_zero])
    · rw [← hd]; exact hB
    · rw [← hd, ← hδ]; exact hA
  rcases eq_or_ne B₂ 0 with hB₂0 | hB₂0
  · exact hfin f₂ hf₂V hf₂0 A₂ B₂ hP₂ (by intro m hm; simp [hB₂0] at hm) hA₂''
  rcases eq_or_ne A₁ 0 with hA₁0 | hA₁0
  · exact hfin f₁ hf₁V hf₁0 A₁ B₁ hP₁ hB₁' (by intro m hm; simp [hA₁0] at hm)
  have hprod : B₁ * A₂ ≠ 0 := by rw [hx]; exact mul_ne_zero hB₂0 hA₁0
  have hB₁0 : B₁ ≠ 0 := left_ne_zero_of_mul hprod
  have hA₂0 : A₂ ≠ 0 := right_ne_zero_of_mul hprod
  have hdeg := congrArg natDegree hx
  rw [natDegree_mul hB₁0 hA₂0, natDegree_mul hB₂0 hA₁0] at hdeg
  have e1 := natDegree_add_le_of_coeff hB₁0 hB₁'
  have e2 := natDegree_add_le_of_coeff hA₂0 hA₂''
  rcases le_or_gt B₂.natDegree B₁.natDegree with hle | hgt
  · refine hfin f₂ hf₂V hf₂0 A₂ B₂ hP₂ (fun m hm => ?_) hA₂''
    have := le_natDegree_of_ne_zero hm
    omega
  · refine hfin f₁ hf₁V hf₁0 A₁ B₁ hP₁ hB₁' (fun m hm => ?_)
    have := le_natDegree_of_ne_zero hm
    omega

/-! ### Obstruction lemmas -/

/-- To show `lam (q * h) = 0` for `deg h < N` it is enough to test monomials. -/
theorem lam_eq_zero_of_X_pow (lam : F[X] →ₗ[F] F) (q : F[X]) (N : ℕ)
    (h : ∀ m, m < N → lam (q * X ^ m) = 0) : ∀ f ∈ degreeLT F N, lam (q * f) = 0 := by
  intro f hf
  rw [lam_mul_eq_sum N lam q hf]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [mul_comm (X ^ i) q, h i (Finset.mem_range.1 hi), mul_zero]

/-- If `φ, ψ` are orthogonal to every kernel element `g * u`, then `lam (φ * ψ) = 0`. -/
theorem lam_mul_eq_zero_of_orth {n k : ℕ} (hn : 1 ≤ n) (lam : F[X] →ₗ[F] F) {g : F[X]}
    (h3 : ∀ f ∈ degreeLT F n, catMap n lam (catMap n lam (catMap n lam f)) = 0)
    (hgen : ∀ f ∈ degreeLT F n, catMap n lam f = 0 → ∃ u ∈ degreeLT F (n - k), f = g * u)
    {φ ψ : F[X]} (hφ : φ ∈ degreeLT F n) (hψ : ψ ∈ degreeLT F n)
    (hφo : ∀ u ∈ degreeLT F (n - k), (φ * (g * u)).coeff (n - 1) = 0)
    (hψo : ∀ u ∈ degreeLT F (n - k), (ψ * (g * u)).coeff (n - 1) = 0) :
    lam (φ * ψ) = 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_range_of_orth hn lam hφ fun h hh hS => by
    obtain ⟨u, hu, rfl⟩ := hgen h hh hS
    exact hφo u hu
  obtain ⟨b, hb, rfl⟩ := mem_range_of_orth hn lam hψ fun h hh hS => by
    obtain ⟨u, hu, rfl⟩ := hgen h hh hS
    exact hψo u hu
  exact lam_range_mul_range hn lam h3 ha hb

/-- Obstruction at infinity: if `4 * deg g ≤ k`, then `lam` kills every polynomial of degree
`< n`. -/
theorem infinity_obstruction {n k : ℕ} (hn : 1 ≤ n) (lam : F[X] →ₗ[F] F) {g : F[X]}
    (h3 : ∀ f ∈ degreeLT F n, catMap n lam (catMap n lam (catMap n lam f)) = 0)
    (hgen : ∀ f ∈ degreeLT F n, catMap n lam f = 0 → ∃ u ∈ degreeLT F (n - k), f = g * u)
    (hgann : ∀ h ∈ degreeLT F (2 * n - 1 - k), lam (g * h) = 0)
    (hg0 : g ≠ 0) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hinf : 4 * g.natDegree ≤ k) :
    ∀ f ∈ degreeLT F n, lam f = 0 := by
  have horth : ∀ i, i + g.natDegree < k → ∀ u ∈ degreeLT F (n - k),
      ((X : F[X]) ^ i * (g * u)).coeff (n - 1) = 0 := by
    intro i hi u hu
    have h1 := natDegree_lt_of_mem_degreeLT (by omega) hu
    apply coeff_eq_zero_of_natDegree_lt
    have h2 := natDegree_mul_le (p := (X : F[X]) ^ i) (q := g * u)
    have h3 := natDegree_mul_le (p := g) (q := u)
    rw [natDegree_X_pow] at h2
    omega
  have hmem : ∀ i, i < n → (X : F[X]) ^ i ∈ degreeLT F n := fun i hi =>
    mem_degreeLT_of_natDegree_lt (by rwa [natDegree_X_pow])
  have hlow : ∀ f ∈ degreeLT F (2 * (k - g.natDegree) - 1), lam f = 0 := by
    intro f hf
    rw [← one_mul f]
    refine lam_eq_zero_of_X_pow lam 1 _ (fun m hm => ?_) f hf
    obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i + j = m ∧ i + g.natDegree < k ∧ j + g.natDegree < k :=
      ⟨min m (k - g.natDegree - 1), m - min m (k - g.natDegree - 1), by omega, by omega, by omega⟩
    rw [one_mul, ← hij, pow_add]
    exact lam_mul_eq_zero_of_orth hn lam h3 hgen (hmem i (by omega)) (hmem j (by omega))
      (horth i hi) (horth j hj)
  intro f hf
  have hmod : f % g ∈ degreeLT F g.natDegree := by
    rw [mem_degreeLT, ← degree_eq_natDegree hg0]
    exact EuclideanDomain.mod_lt _ hg0
  have hdiv := EuclideanDomain.div_add_mod f g
  have hq : f / g ∈ degreeLT F (n - g.natDegree) := by
    apply mem_degreeLT_of_mul hg0
    rw [show g * (f / g) = f - f % g by linear_combination hdiv]
    exact Submodule.sub_mem _ hf (degreeLT_mono (by omega) hmod)
  rw [← hdiv, map_add, hgann _ (degreeLT_mono (by omega) hq),
    hlow _ (degreeLT_mono (by omega) hmod), add_zero]

/-- Obstruction at finite points: if `X^n + κ = g₁ c`, `g = g₁ gs`, `g₁ K = c^2 Y` with
`gs, K` coprime and `k + 1 + deg Y ≤ 3 deg g₁`, then `lam` kills `(X^n + κ) h` for
`deg h ≤ n - 2`. -/
theorem point_obstruction {n k : ℕ} (hn : 1 ≤ n) (lam : F[X] →ₗ[F] F) {g : F[X]}
    (h3 : ∀ f ∈ degreeLT F n, catMap n lam (catMap n lam (catMap n lam f)) = 0)
    (hgen : ∀ f ∈ degreeLT F n, catMap n lam f = 0 → ∃ u ∈ degreeLT F (n - k), f = g * u)
    (hgann : ∀ h ∈ degreeLT F (2 * n - 1 - k), lam (g * h) = 0)
    (hg0 : g ≠ 0) (hgk : g.natDegree ≤ k) (hkn : k ≤ n - 1) {κ : F} {g₁ gs c K Y : F[X]}
    (hg : g = g₁ * gs) (hE : X ^ n + C κ = g₁ * c) (hK : g₁ * K = c ^ 2 * Y)
    (hcop : IsCoprime gs K) (hY : Y ≠ 0) (hM : k + 1 + Y.natDegree ≤ 3 * g₁.natDegree) :
    ∀ h ∈ degreeLT F (n - 1), lam ((X ^ n + C κ) * h) = 0 := by
  have hg₁ : g₁ ≠ 0 := by rintro rfl; exact hg0 (by rw [hg, zero_mul])
  have hgs : gs ≠ 0 := by rintro rfl; exact hg0 (by rw [hg, mul_zero])
  have hEdeg : (X ^ n + C κ : F[X]).natDegree = n := natDegree_X_pow_add_C
  have hE0 : (X ^ n + C κ : F[X]) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hEdeg
    omega
  have hc : c ≠ 0 := by rintro rfl; exact hE0 (by rw [hE, mul_zero])
  have hK0 : K ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hK
    exact mul_ne_zero (pow_ne_zero 2 hc) hY hK.symm
  have d1 : g₁.natDegree + c.natDegree = n := by rw [← natDegree_mul hg₁ hc, ← hE, hEdeg]
  have d2 : g₁.natDegree + K.natDegree = 2 * c.natDegree + Y.natDegree := by
    rw [← natDegree_mul hg₁ hK0, hK, natDegree_mul (pow_ne_zero 2 hc) hY, natDegree_pow]
  have d3 : g.natDegree = g₁.natDegree + gs.natDegree := by rw [hg, natDegree_mul hg₁ hgs]
  obtain ⟨M, hMdef⟩ : ∃ M, M = g₁.natDegree := ⟨_, rfl⟩
  rw [← hMdef] at d1 d2 d3 hM
  -- step 1: `c * X^i` is in the range for `i < M`
  have hmem : ∀ i, i < M → c * X ^ i ∈ degreeLT F n := by
    intro i hi
    apply mem_degreeLT_of_natDegree_lt
    have := natDegree_mul_le (p := c) (q := (X : F[X]) ^ i)
    rw [natDegree_X_pow] at this
    omega
  have horth : ∀ i, i < M → ∀ u ∈ degreeLT F (n - k), (c * X ^ i * (g * u)).coeff (n - 1) = 0 := by
    intro i hi u hu
    have hfac : c * X ^ i * (g * u) = X ^ n * (X ^ i * (gs * u)) + C κ * (X ^ i * (gs * u)) := by
      linear_combination c * X ^ i * u * hg - X ^ i * (gs * u) * hE
    rw [hfac, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), zero_add, coeff_C_mul]
    have h1 := natDegree_lt_of_mem_degreeLT (by omega) hu
    have h2 := natDegree_mul_le (p := (X : F[X]) ^ i) (q := gs * u)
    have h3 := natDegree_mul_le (p := gs) (q := u)
    rw [natDegree_X_pow] at h2
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  -- step 2: `lam` kills `c^2 ψ` for `deg ψ ≤ 2M - 2`
  have hsq : ∀ ψ ∈ degreeLT F (2 * M - 1), lam (c ^ 2 * ψ) = 0 := by
    refine lam_eq_zero_of_X_pow lam (c ^ 2) _ fun m hm => ?_
    obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i + j = m ∧ i < M ∧ j < M :=
      ⟨min m (M - 1), m - min m (M - 1), by omega, by omega, by omega⟩
    rw [← hij, show c ^ 2 * X ^ (i + j) = (c * X ^ i) * (c * X ^ j) by ring]
    exact lam_mul_eq_zero_of_orth hn lam h3 hgen (hmem i hi) (hmem j hj) (horth i hi) (horth j hj)
  -- step 3: `lam` kills `g₁ H` for `deg H ≤ 2n - 2 - M`
  have hg₁ann : ∀ H ∈ degreeLT F (2 * n - 1 - M), lam (g₁ * H) = 0 := by
    intro H hH
    obtain ⟨u, hu, v, hv, rfl⟩ := sylvester_surjective hcop hK0 (θ := k - M)
      (N := 2 * n - 1 - M) (by omega) (by omega) hH
    have hsplit : g₁ * (gs * u + K * v) = g * u + c ^ 2 * (Y * v) := by
      linear_combination -u * hg + v * hK
    rw [hsplit, map_add, hgann u (degreeLT_mono (by omega) hu),
      hsq _ (mul_mem_degreeLT le_rfl hv (by omega)), add_zero]
  -- step 4
  intro h hh
  rw [hE, mul_assoc]
  exact hg₁ann _ (mul_mem_degreeLT le_rfl hh (by omega))

/-- Cancelling a power in a divisibility with truncated subtraction. -/
theorem pow_sub_dvd_of_dvd {x A : F[X]} (hx : x ≠ 0) {a p : ℕ} (h : x ^ a ∣ A * x ^ p) :
    x ^ (a - p) ∣ A := by
  rcases le_total a p with hle | hle
  · rw [Nat.sub_eq_zero_of_le hle, pow_zero]
    exact one_dvd A
  · have hsplit : x ^ a = x ^ (a - p) * x ^ p := by rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit] at h
    exact (mul_dvd_mul_iff_right (pow_ne_zero p hx)).1 h

theorem not_dvd_coprime (ρ : F) {q : F[X]} (h : ¬ (X - C ρ) ∣ q) : IsCoprime q (X - C ρ) :=
  ((irreducible_X_sub_C ρ).coprime_iff_not_dvd.2 h).symm

/-- One-point case: `X^n + κ = (X - ρ)^n`. -/
theorem one_point {n k d : ℕ} (hn : 1 ≤ n) (lam : F[X] →ₗ[F] F) {g : F[X]}
    (h3 : ∀ f ∈ degreeLT F n, catMap n lam (catMap n lam (catMap n lam f)) = 0)
    (hgen : ∀ f ∈ degreeLT F n, catMap n lam f = 0 → ∃ u ∈ degreeLT F (n - k), f = g * u)
    (hgann : ∀ h ∈ degreeLT F (2 * n - 1 - k), lam (g * h) = 0)
    (hg0 : g ≠ 0) (hgk : g.natDegree ≤ k) (hkn : k ≤ n - 1) (hk1 : 1 ≤ k)
    (hk3 : 3 * k ≤ 2 * n) {κ ρ : F} (hE : (X ^ n + C κ : F[X]) = (X - C ρ) ^ n) {u A : F[X]}
    (hA0 : A ≠ 0) (hAd : A.natDegree + (k + d) ≤ 2 * g.natDegree)
    (hP : g * (g * u) = (X ^ n + C κ) * A) :
    ∀ h ∈ degreeLT F (n - 1), lam ((X ^ n + C κ) * h) = 0 := by
  obtain ⟨gs, hg, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg0 ρ
  generalize rootMultiplicity ρ g = m at hg
  have hl0 : (X - C ρ : F[X]) ≠ 0 := X_sub_C_ne_zero ρ
  have hgs0 : gs ≠ 0 := by rintro rfl; exact hg0 (by rw [hg, mul_zero])
  have hcop := not_dvd_coprime ρ hndvd
  have hdg : g.natDegree = m + gs.natDegree := by
    rw [hg, natDegree_mul (pow_ne_zero m hl0) hgs0, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hdvd : gs ^ 2 ∣ A := by
    have h1 : gs ^ 2 ∣ A * (X - C ρ) ^ n := by
      refine ⟨((X - C ρ) ^ m) ^ 2 * u, ?_⟩
      rw [hE] at hP
      linear_combination -hP + (g + (X - C ρ) ^ m * gs) * u * hg
    exact (hcop.pow (m := 2) (n := n)).dvd_of_dvd_mul_right h1
  have hdA := natDegree_le_of_dvd hdvd hA0
  rw [natDegree_pow] at hdA
  refine point_obstruction hn lam h3 hgen hgann hg0 hgk hkn (g₁ := (X - C ρ) ^ m) (gs := gs)
    (c := (X - C ρ) ^ (n - m)) (K := (X - C ρ) ^ (2 * n - 3 * m)) (Y := 1) hg ?_ ?_
    (hcop.pow_right) one_ne_zero ?_
  · rw [hE, ← pow_add, show m + (n - m) = n by omega]
  · rw [← pow_add, mul_one, ← pow_mul]
    congr 1
    omega
  · rw [natDegree_one, natDegree_pow, natDegree_X_sub_C]
    omega

/-- Two-point case: `n = 2p` and `X^n + κ = (X - ρ)^p (X - σ)^p` with `ρ ≠ σ`. -/
theorem two_point {n p k d : ℕ} (hn : 1 ≤ n) (hnp : n = 2 * p) (lam : F[X] →ₗ[F] F) {g : F[X]}
    (h3 : ∀ f ∈ degreeLT F n, catMap n lam (catMap n lam (catMap n lam f)) = 0)
    (hgen : ∀ f ∈ degreeLT F n, catMap n lam f = 0 → ∃ u ∈ degreeLT F (n - k), f = g * u)
    (hgann : ∀ h ∈ degreeLT F (2 * n - 1 - k), lam (g * h) = 0)
    (hg0 : g ≠ 0) (hgk : g.natDegree ≤ k) (hkn : k ≤ n - 1) (hk1 : 1 ≤ k) (hkd : k ≤ 2 * d)
    (hk3 : 3 * k ≤ 2 * n) {κ ρ σ : F} (hρσ : ρ ≠ σ)
    (hE : (X ^ n + C κ : F[X]) = (X - C ρ) ^ p * (X - C σ) ^ p) {u A : F[X]}
    (hA0 : A ≠ 0) (hAd : A.natDegree + (k + d) ≤ 2 * g.natDegree)
    (hP : g * (g * u) = (X ^ n + C κ) * A) :
    ∀ h ∈ degreeLT F (n - 1), lam ((X ^ n + C κ) * h) = 0 := by
  obtain ⟨q, hgq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg0 ρ
  generalize rootMultiplicity ρ g = a at hgq
  have hq0 : q ≠ 0 := by rintro rfl; exact hg0 (by rw [hgq, mul_zero])
  obtain ⟨gs, hqgs, hgsσ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 σ
  generalize rootMultiplicity σ q = b at hqgs
  have hgsρ : ¬ (X - C ρ) ∣ gs := fun h => hq (by rw [hqgs]; exact h.mul_left _)
  have hgs0 : gs ≠ 0 := by rintro rfl; exact hq0 (by rw [hqgs, mul_zero])
  have hlρ : (X - C ρ : F[X]) ≠ 0 := X_sub_C_ne_zero ρ
  have hlσ : (X - C σ : F[X]) ≠ 0 := X_sub_C_ne_zero σ
  have hcρ := not_dvd_coprime ρ hgsρ
  have hcσ := not_dvd_coprime σ hgsσ
  have hρσ' : IsCoprime (X - C ρ : F[X]) (X - C σ) := isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hρσ))
  have hg : g = ((X - C ρ) ^ a * (X - C σ) ^ b) * gs := by rw [hgq, hqgs]; ring
  have hdlin : ∀ i j : ℕ, ((X - C ρ) ^ i * (X - C σ) ^ j : F[X]).natDegree = i + j := by
    intro i j
    rw [natDegree_mul (pow_ne_zero i hlρ) (pow_ne_zero j hlσ), natDegree_pow, natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one]
  have hlin0 : ∀ i j : ℕ, ((X - C ρ) ^ i * (X - C σ) ^ j : F[X]) ≠ 0 := fun i j =>
    mul_ne_zero (pow_ne_zero i hlρ) (pow_ne_zero j hlσ)
  have hdg : g.natDegree = a + b + gs.natDegree := by
    rw [hg, natDegree_mul (hlin0 a b) hgs0, hdlin]
  have hfull : (X - C ρ) ^ (2 * a) * (X - C σ) ^ (2 * b) * gs ^ 2 * u =
      A * (X - C ρ) ^ p * (X - C σ) ^ p := by
    rw [hE] at hP
    rw [hg] at hP
    linear_combination hP
  -- the three coprime divisors of `A`
  have hdρ : (X - C ρ) ^ (2 * a - p) ∣ A := by
    apply pow_sub_dvd_of_dvd hlρ (p := p)
    have h1 : (X - C ρ) ^ (2 * a) ∣ A * (X - C ρ) ^ p * (X - C σ) ^ p := by
      rw [← hfull]
      exact ⟨(X - C σ) ^ (2 * b) * gs ^ 2 * u, by ring⟩
    exact (hρσ'.pow).dvd_of_dvd_mul_right h1
  have hdσ : (X - C σ) ^ (2 * b - p) ∣ A := by
    apply pow_sub_dvd_of_dvd hlσ (p := p)
    have h1 : (X - C σ) ^ (2 * b) ∣ A * (X - C σ) ^ p * (X - C ρ) ^ p := by
      refine ⟨(X - C ρ) ^ (2 * a) * gs ^ 2 * u, ?_⟩
      linear_combination -hfull
    exact (hρσ'.symm.pow).dvd_of_dvd_mul_right h1
  have hdgs : gs ^ 2 ∣ A := by
    have h1 : gs ^ 2 ∣ A * ((X - C ρ) ^ p * (X - C σ) ^ p) := by
      refine ⟨(X - C ρ) ^ (2 * a) * (X - C σ) ^ (2 * b) * u, ?_⟩
      linear_combination -hfull
    exact ((hcρ.pow (m := 2) (n := p)).mul_right (hcσ.pow (m := 2) (n := p))).dvd_of_dvd_mul_right h1
  have hdall : ((X - C ρ) ^ (2 * a - p) * (X - C σ) ^ (2 * b - p)) * gs ^ 2 ∣ A := by
    apply IsCoprime.mul_dvd _ ((hρσ'.pow).mul_dvd hdρ hdσ) hdgs
    exact ((hcρ.pow (m := 2) (n := 2 * a - p)).mul_right
      (hcσ.pow (m := 2) (n := 2 * b - p))).symm
  have hdA := natDegree_le_of_dvd hdall hA0
  rw [natDegree_mul (hlin0 _ _) (pow_ne_zero 2 hgs0), hdlin, natDegree_pow] at hdA
  have hap : a ≤ p := by omega
  have hbp : b ≤ p := by omega
  refine point_obstruction hn lam h3 hgen hgann hg0 hgk hkn
    (g₁ := (X - C ρ) ^ a * (X - C σ) ^ b) (gs := gs)
    (c := (X - C ρ) ^ (p - a) * (X - C σ) ^ (p - b))
    (K := (X - C ρ) ^ (2 * p - 3 * a) * (X - C σ) ^ (2 * p - 3 * b))
    (Y := (X - C ρ) ^ (3 * a - 2 * p) * (X - C σ) ^ (3 * b - 2 * p)) hg ?_ ?_
    ((hcρ.pow_right).mul_right (hcσ.pow_right)) (hlin0 _ _) ?_
  · have h1 : ∀ (x : F[X]) (i : ℕ), i ≤ p → x ^ p = x ^ i * x ^ (p - i) := fun x i hi => by
      rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [hE]
    linear_combination (X - C σ) ^ p * h1 (X - C ρ) a hap +
      (X - C ρ) ^ a * (X - C ρ) ^ (p - a) * h1 (X - C σ) b hbp
  · have h1 : ∀ (x : F[X]) (i : ℕ), i ≤ p →
        x ^ i * x ^ (2 * p - 3 * i) = (x ^ (p - i)) ^ 2 * x ^ (3 * i - 2 * p) := fun x i hi => by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    linear_combination (X - C σ) ^ b * (X - C σ) ^ (2 * p - 3 * b) * h1 (X - C ρ) a hap +
      ((X - C ρ) ^ (p - a)) ^ 2 * (X - C ρ) ^ (3 * a - 2 * p) * h1 (X - C σ) b hbp
  · rw [hdlin, hdlin]
    omega

/-! ### The degree constraint for `n = p`, `2p` and `9` -/

/-- The numerical constraints on a minimal solution `g (g u) = B + X^n A`, packaged so that the
core theorem can be applied for `n = p`, `n = 2p` and `n = 9`. -/
def WronskianRigid (F : Type) [Field F] (n : ℕ) : Prop :=
  ∀ (k d : ℕ) (g u A B : F[X]), g ≠ 0 → u ≠ 0 → g.natDegree ≤ k → 3 * k ≤ 2 * n → k ≤ 2 * d →
    g * (g * u) = B + X ^ n * A → (∀ m, B.coeff m ≠ 0 → m + d ≤ k) →
    (∀ m, A.coeff m ≠ 0 → m + (k + d) ≤ 2 * g.natDegree) → wronskian A B = 0 →
    A = 0 ∨ ∃ κ : F, B = C κ * A

theorem wronskianRigid_of_le_two_mul {n p : ℕ} [CharP F p] (hp : 1 ≤ p) (hnp : n ≤ 2 * p) :
    WronskianRigid F n := by
  intro k d g u A B _ _ hgk hk3 hkd _ hB hA hW
  rcases eq_or_ne A 0 with hA0 | hA0
  · exact Or.inl hA0
  right
  have h1 := hA A.natDegree (leadingCoeff_ne_zero.2 hA0)
  refine proportional_of_wronskian (p := p) hA0 (by omega) ?_ hW
  rcases eq_or_ne B 0 with rfl | hB0
  · rw [natDegree_zero]; omega
  · have h2 := hB B.natDegree (leadingCoeff_ne_zero.2 hB0)
    omega

/-- In characteristic `3`, a polynomial of degree `≤ 6` with zero derivative is
`g₀ + g₃ X^3 + g₆ X^6`. -/
theorem eq_of_derivative_eq_zero_three [CharP F 3] {g : F[X]} (hg : derivative g = 0)
    (hd : g.natDegree ≤ 6) :
    g = C (g.coeff 0) + C (g.coeff 3) * X ^ 3 + C (g.coeff 6) * X ^ 6 := by
  have hz : ∀ m : ℕ, ¬ 3 ∣ m + 1 → g.coeff (m + 1) = 0 := by
    intro m hm
    have h1 := congrArg (fun q => q.coeff m) hg
    simp only [coeff_derivative, coeff_zero] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact h2
    · exact absurd ((CharP.cast_eq_zero_iff F 3 (m + 1)).1 (by exact_mod_cast h2)) hm
  ext m
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge m 7 with hm | hm
  · have h1 := hz 0 (by decide)
    have h2 := hz 1 (by decide)
    have h4 := hz 3 (by decide)
    have h5 := hz 4 (by decide)
    simp only [Nat.reduceAdd] at h1 h2 h4 h5
    interval_cases m <;> simp [h1, h2, h4, h5]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    ring

theorem wronskianRigid_nine [CharP F 3] : WronskianRigid F 9 := by
  intro k d g u A B hg0 hu0 hgk hk3 hkd hP hB hA hW
  rcases eq_or_ne A 0 with hA0 | hA0
  · exact Or.inl hA0
  right
  obtain ⟨κ, D, hBD, hDa, hWD⟩ := exists_sub_of_wronskian hA0 hW
  refine ⟨κ, ?_⟩
  rcases eq_or_ne D 0 with rfl | hD0
  · rw [hBD, add_zero]
  exfalso
  have hAlead : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hA0
  have hDlead : D.coeff D.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hD0
  have hAd := hA A.natDegree hAlead
  have hne : D.natDegree ≠ A.natDegree := fun h => hDlead (by rw [h]; exact hDa)
  have hmod : A.natDegree ≡ D.natDegree [MOD 3] :=
    (CharP.cast_eq_iff_mod_eq F 3).1 (natDegree_cast_eq_of_wronskian hA0 hD0 hWD)
  have hmod' : A.natDegree % 3 = D.natDegree % 3 := hmod
  have hDd : D.natDegree + d ≤ k := by
    by_contra hcon
    apply hDlead
    have h1 : B.coeff D.natDegree = 0 := by
      by_contra h; exact hcon (hB _ h)
    have h2 : A.coeff D.natDegree = 0 := by
      by_contra h; have := hA _ h; omega
    rw [hBD, coeff_add, coeff_C_mul, h2, mul_zero, zero_add] at h1
    exact h1
  -- degree of both sides of `g (g u) = B + X^9 A`
  have hBdeg : B.natDegree ≤ 3 := by
    rcases eq_or_ne B 0 with rfl | hB0
    · rw [natDegree_zero]; omega
    · have := hB B.natDegree (leadingCoeff_ne_zero.2 hB0)
      omega
  have hdeg : 2 * g.natDegree + u.natDegree = 9 + A.natDegree := by
    have hX : (X ^ 9 * A).natDegree = 9 + A.natDegree := by
      rw [natDegree_mul (pow_ne_zero 9 X_ne_zero) hA0, natDegree_X_pow]
    have h1 : (B + X ^ 9 * A).natDegree = 9 + A.natDegree := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hX]
    rw [← h1, ← hP, natDegree_mul hg0 (mul_ne_zero hg0 hu0), natDegree_mul hg0 hu0]
    ring
  have hcase : A.natDegree = 3 ∧ D.natDegree = 0 ∧ g.natDegree = 6 ∧ u.natDegree = 0 ∧ d = 3 ∧
      k = 6 := by omega
  obtain ⟨ha, hdD, hgd, hud, hd3, hk6⟩ := hcase
  have hA' : derivative A = 0 := by
    rw [eq_C_of_natDegree_eq_zero hdD] at hWD
    rw [wronskian, derivative_C, mul_zero, zero_sub, neg_eq_zero] at hWD
    refine (mul_eq_zero.1 hWD).resolve_right (C_ne_zero.2 ?_)
    rwa [hdD] at hDlead
  have hB' : derivative B = 0 := by
    rw [hBD, eq_C_of_natDegree_eq_zero hdD, derivative_add, derivative_C_mul, hA', derivative_C]
    ring
  have hu : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hud
  have hu0' : u.coeff 0 ≠ 0 := fun h => hu0 (by rw [hu, h, C_0])
  have h3F : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  have h2F : (2 : F) ≠ 0 := by
    intro h
    have : (1 : F) = 0 := by linear_combination h3F - h
    exact one_ne_zero this
  have hg' : derivative g = 0 := by
    have h1 := congrArg derivative hP
    rw [hu, derivative_add, derivative_mul, derivative_mul, derivative_mul, derivative_C, hA', hB',
      derivative_X_pow] at h1
    have h9 : (C ((9 : ℕ) : F) : F[X]) = 0 := by
      rw [C_eq_zero]
      push_cast
      linear_combination 3 * h3F
    rw [h9] at h1
    have h2 : derivative g * (g * (C 2 * C (u.coeff 0))) = 0 := by
      rw [show (C 2 : F[X]) = 2 from rfl]
      linear_combination h1
    refine (mul_eq_zero.1 h2).resolve_right ?_
    exact mul_ne_zero hg0 (mul_ne_zero (C_ne_zero.2 h2F) (C_ne_zero.2 hu0'))
  have hgform := eq_of_derivative_eq_zero_three hg' hgd.le
  generalize g.coeff 0 = x at hgform
  generalize g.coeff 3 = y at hgform
  generalize g.coeff 6 = z at hgform
  generalize u.coeff 0 = w at hu hu0'
  have hexp : g * (g * u) = C (w * x ^ 2) + C (2 * w * x * y) * X ^ 3 +
      C (w * (y ^ 2 + 2 * x * z)) * X ^ 6 + C (2 * w * y * z) * X ^ 9 + C (w * z ^ 2) * X ^ 12 := by
    rw [hgform, hu]
    simp only [map_add, map_mul, map_pow]
    rw [show (C 2 : F[X]) = 2 from rfl]
    ring
  have hcoef : ∀ m, (g * (g * u)).coeff m = B.coeff m + if 9 ≤ m then A.coeff (m - 9) else 0 := by
    intro m
    rw [hP, coeff_add, coeff_X_pow_mul']
  have hB0 : ∀ m, 3 < m → B.coeff m = 0 := fun m hm =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have c0 := hcoef 0
  have c3 := hcoef 3
  have c6 := hcoef 6
  have c9 := hcoef 9
  have c12 := hcoef 12
  rw [hB0 6 (by decide)] at c6
  rw [hB0 9 (by decide)] at c9
  rw [hB0 12 (by decide)] at c12
  have key : ∀ (a₀ a₃ a₆ a₉ a₁₂ : F) (m : ℕ), (C a₀ + C a₃ * X ^ 3 + C a₆ * X ^ 6 + C a₉ * X ^ 9 +
      C a₁₂ * X ^ 12 : F[X]).coeff m = (if m = 0 then a₀ else 0) + (if m = 3 then a₃ else 0) +
        (if m = 6 then a₆ else 0) + (if m = 9 then a₉ else 0) + (if m = 12 then a₁₂ else 0) := by
    intro a₀ a₃ a₆ a₉ a₁₂ m
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, mul_ite, mul_one, mul_zero]
  rw [hexp, key] at c0 c3 c6 c9 c12
  norm_num at c0 c3 c6 c9 c12
  have hy : y ^ 2 + 2 * x * z = 0 := c6.resolve_left hu0'
  have hD3 : B.coeff 3 = κ * A.coeff 3 := by
    rw [hBD, coeff_add, coeff_C_mul, show D.coeff 3 = 0 from ha ▸ hDa, add_zero]
  have hD0' : B.coeff 0 = κ * A.coeff 0 + D.coeff 0 := by
    rw [hBD, coeff_add, coeff_C_mul]
  rw [ha] at hAlead
  rw [hdD] at hDlead
  apply mul_ne_zero hDlead hAlead
  linear_combination (-A.coeff 3) * hD0' + A.coeff 0 * hD3 - w * z ^ 2 * c0 - B.coeff 0 * c12 +
    2 * w * y * z * c3 + B.coeff 3 * c9 - 4 * w ^ 2 * x * z * hy + 3 * w ^ 2 * x ^ 2 * z ^ 2 * h3F

/-! ### The core dichotomy -/

/-- Shape of `X^n + κ` over an algebraically closed field: a pure `n`-th power, or a product of
two `(n/2)`-th powers. -/
def SplitsInPowers (F : Type) [Field F] (n : ℕ) : Prop :=
  ∀ κ : F, (∃ ρ : F, (X ^ n + C κ : F[X]) = (X - C ρ) ^ n) ∨
    ∃ (p : ℕ) (ρ σ : F), n = 2 * p ∧ ρ ≠ σ ∧
      (X ^ n + C κ : F[X]) = (X - C ρ) ^ p * (X - C σ) ^ p

/-- For `n ≥ 1` with `(n : F) = 0`, `SplitsInPowers F n`, and `WronskianRigid F n`, if
`catMap n lam` is cube-zero on degree `< n`, then either `lam` kills degree `< n`, or
`lam` kills `(X^n + κ) h` for some `κ` and all `deg h ≤ n - 2`. -/
theorem core_dichotomy {n : ℕ} (hn : 1 ≤ n) (hn0 : (n : F) = 0) (lam : F[X] →ₗ[F] F)
    (h3 : ∀ f ∈ degreeLT F n, catMap n lam (catMap n lam (catMap n lam f)) = 0)
    (hsplit : SplitsInPowers F n) (hrig : WronskianRigid F n) :
    (∀ f ∈ degreeLT F n, lam f = 0) ∨
      ∃ κ : F, ∀ h ∈ degreeLT F (n - 1), lam ((X ^ n + C κ) * h) = 0 := by
  obtain ⟨hRI, hRV, hVI⟩ := rank_bounds lam h3
  have hfin := finiteDimensional_degreeLT (F := F) n
  have hRle : (degreeLT F n).map (catMap n lam) ≤ degreeLT F n := by
    rintro _ ⟨a, _, rfl⟩
    exact catMap_mem n lam a
  have hVfin : FiniteDimensional F ((degreeLT F n).map (catMap n lam) ⊓
      LinearMap.ker (catMap n lam) : Submodule F F[X]) :=
    Submodule.finiteDimensional_of_le (inf_le_left.trans hRle)
  have hker : ∃ f ∈ degreeLT F n, f ≠ 0 ∧ catMap n lam f = 0 := by
    have hne : (degreeLT F n ⊓ LinearMap.ker (catMap n lam) : Submodule F F[X]) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hRI hVI
      omega
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨f, hf.1, hf0, LinearMap.mem_ker.1 hf.2⟩
  obtain ⟨k, g, hg0, hgk, hkn, hgann, hgen⟩ := exists_generator hn lam hker
  have hIk : Module.finrank F (degreeLT F n ⊓ LinearMap.ker (catMap n lam) : Submodule F F[X]) ≤
      n - k := by
    have hfin' := finiteDimensional_degreeLT (F := F) (n - k)
    have hle : (degreeLT F n ⊓ LinearMap.ker (catMap n lam) : Submodule F F[X]) ≤
        (degreeLT F (n - k)).map (LinearMap.mulLeft F g) := by
      rintro f ⟨hf, hfS⟩
      obtain ⟨u, hu, rfl⟩ := hgen f hf (LinearMap.mem_ker.1 hfS)
      exact ⟨u, hu, rfl⟩
    calc _ ≤ Module.finrank F ((degreeLT F (n - k)).map (LinearMap.mulLeft F g)) :=
          Submodule.finrank_mono hle
      _ ≤ Module.finrank F (degreeLT F (n - k)) := Submodule.finrank_map_le _ _
      _ = n - k := finrank_degreeLT_eq _
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · -- `g` is a nonzero constant, so `lam` vanishes
    left
    intro f hf
    have hgC := eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hgk)
    have hgc0 : g.coeff 0 ≠ 0 := fun h => hg0 (by rw [hgC, h, C_0])
    have h1 := hgann (C (g.coeff 0)⁻¹ * f)
      (mul_mem_degreeLT (a := 0) (natDegree_C _).le hf (by omega))
    rwa [← mul_assoc, hgC, coeff_C_zero, ← C_mul, mul_inv_cancel₀ hgc0, C_1, one_mul] at h1
  by_cases hinf : 4 * g.natDegree ≤ k
  · exact Or.inl (infinity_obstruction hn lam h3 hgen hgann hg0 hk1 hkn hinf)
  right
  have hV : ∀ f ∈ ((degreeLT F n).map (catMap n lam) ⊓ LinearMap.ker (catMap n lam) :
      Submodule F F[X]), ∃ u ∈ degreeLT F (n - k), f = g * u := fun f hf =>
    hgen f (hRle hf.1) (LinearMap.mem_ker.1 hf.2)
  have hVc : ∀ f ∈ ((degreeLT F n).map (catMap n lam) ⊓ LinearMap.ker (catMap n lam) :
      Submodule F F[X]), ∀ m, k ≤ m → m < n → (g * f).coeff m = 0 := by
    rintro f ⟨⟨a, ha, rfl⟩, _⟩ m hkm hmn
    have h1 : (catMap n lam a * (g * X ^ (n - 1 - m))).coeff (n - 1) = 0 := by
      have hmem : g * X ^ (n - 1 - m) ∈ degreeLT F n :=
        mul_mem_degreeLT (a := k) (b := n - k) hgk
          (mem_degreeLT_of_natDegree_lt (by rw [natDegree_X_pow]; omega)) (by omega)
      rw [coeff_catMap_mul hn lam a hmem, mul_comm]
      have := (catMap_eq_zero_iff lam (g * X ^ (n - 1 - m))).2 (fun h hh => by
        rw [mul_assoc]
        exact hgann _ (mul_mem_degreeLT (a := n - 1 - k) (b := n)
          (by rw [natDegree_X_pow]; omega) hh (by omega)))
      exact (catMap_eq_zero_iff lam _).1 this a ha
    rw [show catMap n lam a * (g * X ^ (n - 1 - m)) = (g * catMap n lam a) * X ^ (n - 1 - m) by
      ring, coeff_mul_X_pow', ite_eq_left (by omega)] at h1
    rwa [show n - 1 - (n - 1 - m) = m by omega] at h1
  obtain ⟨u, A, B, hu0, hP, hB, hA, hW⟩ := exists_minimal_solution _ hg0 hgk hk1 hkn (by omega)
    hn0 hV hVc
  generalize Module.finrank F ((degreeLT F n).map (catMap n lam) ⊓
    LinearMap.ker (catMap n lam) : Submodule F F[X]) = d at hRV hVI hB hA
  rcases eq_or_ne A 0 with rfl | hA0
  · exfalso
    rw [mul_zero, add_zero] at hP
    have hB0 : B ≠ 0 := by rw [← hP]; exact mul_ne_zero hg0 (mul_ne_zero hg0 hu0)
    have h1 := hB B.natDegree (leadingCoeff_ne_zero.2 hB0)
    rw [← hP, natDegree_mul hg0 (mul_ne_zero hg0 hu0), natDegree_mul hg0 hu0] at h1
    omega
  obtain ⟨κ, hκ⟩ := (hrig k d g u A B hg0 hu0 hgk (by omega) (by omega) hP hB hA hW).resolve_left hA0
  have hPκ : g * (g * u) = (X ^ n + C κ) * A := by rw [hP, hκ]; ring
  have hAd := hA A.natDegree (leadingCoeff_ne_zero.2 hA0)
  refine ⟨κ, ?_⟩
  rcases hsplit κ with ⟨ρ, hE⟩ | ⟨p, ρ, σ, hnp, hρσ, hE⟩
  · exact one_point hn lam h3 hgen hgann hg0 hgk hkn hk1 (by omega) hE hA0 hAd hPκ
  · exact two_point hn hnp lam h3 hgen hgann hg0 hgk hkn hk1 (by omega) (by omega) hρσ hE hA0 hAd
      hPκ

end ToeplitzCubeZeroE3
