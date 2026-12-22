/-
Copyright (c) 2026 Riccardo Brasca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import PadicModForms.ForMathlib.Finsupp
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import PadicModForms.ForMathlib.WeightedHomogeneous

/-!
# Additional lemmas about multivariable polynomials

Several additions to Mathlib.

We show that a weighted homogeneous polynomial lifts, along a surjective map of coefficient
rings, to a weighted homogeneous polynomial of the same weight, and that a weighted homogeneous
polynomial does not involve the variables whose weight exceeds its own. Finally, a sum of two
distinct monomials with nonzero coefficients is not a monomial, and over a field such a binomial
is irreducible when its exponents are positive and coprime.
-/

public section

namespace MvPolynomial

/-! ### Lifting a weighted homogeneous polynomial -/

variable {σ R S M : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M]

/-- Reducing coefficients commutes with taking a weighted homogeneous component. -/
theorem map_weightedHomogeneousComponent (f : R →+* S) (w : σ → M) (n : M) (P : MvPolynomial σ R) :
    (weightedHomogeneousComponent w n P).map f = weightedHomogeneousComponent w n (P.map f) := by
  classical
  ext d
  simp [coeff_weightedHomogeneousComponent, coeff_map, apply_ite f]

/-- A weighted homogeneous polynomial lifts to a weighted homogeneous polynomial. -/
theorem exists_map_eq_of_isWeightedHomogeneous {f : R →+* S} (hf : Function.Surjective f)
    {w : σ → M} {n : M} {P : MvPolynomial σ S} (hP : IsWeightedHomogeneous w P n) :
    ∃ Q : MvPolynomial σ R, IsWeightedHomogeneous w Q n ∧ Q.map f = P := by
  obtain ⟨Q, rfl⟩ := map_surjective f hf P
  refine ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous n Q, ?_⟩
  rw [map_weightedHomogeneousComponent, hP.weightedHomogeneousComponent_same]

/-! ### Partial derivatives in a variable that is too heavy -/

/-- A polynomial that is weighted homogeneous of weight `n` does not involve a variable of weight
larger than `n`, so its partial derivative in that variable vanishes. -/
theorem IsWeightedHomogeneous.pderiv_eq_zero {w : σ → ℕ} {n : ℕ} {i : σ} {P : MvPolynomial σ R}
    (hP : IsWeightedHomogeneous w P n) (hn : n < w i) : pderiv i P = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hi ↦ absurd hn (not_lt.2 ?_)
  obtain ⟨d, hd, hdi⟩ := (mem_vars_iff_mem_support i).1 hi
  exact hP (mem_support_iff.1 hd) ▸ Finsupp.le_weight_of_ne_zero' w (Finsupp.mem_support_iff.1 hdi)

/-! ### Binomials -/

/-- A sum of two monomials in `Fin 2` variables with distinct exponent vectors and nonzero
coefficients is not a monomial. -/
theorem not_exists_eq_monomial_add_monomial {m n : ℕ} {a b : R}
    (hmn : (Finsupp.single (0 : Fin 2) m) ≠ Finsupp.single 1 n) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ ∃ d r, monomial (Finsupp.single (0 : Fin 2) m) a + monomial (Finsupp.single 1 n) b =
      monomial d r := by
  rintro ⟨d, r, h⟩
  have h0 : a = if Finsupp.single (0 : Fin 2) m = d then r else 0 := by
    simpa [coeff_monomial, hmn] using
      congrArg (fun p : MvPolynomial (Fin 2) R => p.coeff (Finsupp.single 0 m)) h
  have h1 : b = if Finsupp.single (1 : Fin 2) n = d then r else 0 := by
    simpa [coeff_monomial, hmn.symm] using
      congrArg (fun p : MvPolynomial (Fin 2) R => p.coeff (Finsupp.single 1 n)) h
  rcases eq_or_ne d (Finsupp.single 0 m) with rfl | H <;>
  grind

/-- Over a field, a binomial in `Fin 2` variables with nonzero coefficients and positive coprime
exponents is irreducible. -/
theorem irreducible_add_monomial_of_coprime {K : Type*} [Field K] {m n : ℕ} {a b : K}
    (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (ha : a ≠ 0) (hb : b ≠ 0) :
    Irreducible (monomial (Finsupp.single (0 : Fin 2) m) a +
      monomial (Finsupp.single 1 n) b) := by
  let w : Fin 2 → ℕ := ![n, m]
  refine IsWeightedHomogeneous.irreducible_of_unique_lower_weight (w := w) (n := m * n)
    (IsWeightedHomogeneous.add ?_ ?_) (fun i ↦ ?_) (fun k _ hk d e hd he ↦ ?_)
    (not_exists_eq_monomial_add_monomial (fun h ↦ ?_) ha hb)
  · apply isWeightedHomogeneous_monomial
    simp [w, Finsupp.weight_eq_sum, Fin.sum_univ_two, mul_comm]
  · apply isWeightedHomogeneous_monomial
    simp [w, Finsupp.weight_eq_sum, Fin.sum_univ_two, mul_comm]
  · fin_cases i <;> simp [w, hm.ne', hn.ne']
  · exact Finsupp.eq_of_weight_eq_of_lt_lcm hn hm
      (by rwa [Nat.Coprime.lcm_eq_mul (hc.symm), mul_comm]) hd he
  · exact hm.ne' (by simpa using Finsupp.ext_iff.1 h 0)

end MvPolynomial
