/-
Copyright (c) 2026 Riccardo Brasca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/

module

public import PadicModForms.ModP.Basic
public import PadicModForms.ModP.Eisenstein
public import PadicModForms.pLocalInt.Graded
import PadicModForms.ForMathlib.MvPolynomial
import PadicModForms.pLocalInt.Discriminant

/-!
# Evaluation at `E₄` and `E₆` modulo `p`

This file defines evaluation of a polynomial at the reductions of `E₄` and `E₆` modulo `p` and
proves that it is injective on each weighted homogeneous component.

Unlike `evalE₄E₆Int`, the map `evalE₄E₆ModP` forgets the weight: its target is a ring of power
series rather than a graded ring, and it is very far from injective — the whole point of the
mod-`p` theory is that its kernel is nontrivial. Injectivity still holds in one fixed weight,
`evalE₄E₆ModPAtWeight_injective`.
-/

noncomputable section

open DirectSum EisensteinSeries MvPolynomial PowerSeries Finsupp

namespace ModularForm

variable {p n : ℕ} [Fact p.Prime] (P : E₄E₆WeightedHomogeneous n (pLocalInt p))

/-! ### Evaluation modulo `p` -/

/-- Evaluation at the reductions of `E₄` and `E₆` modulo `p`. Unlike `evalE₄E₆Int` this lands in
power series, so it forgets the weight. -/
@[expose] public def evalE₄E₆ModP : MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] (ZMod p)⟦X⟧ :=
  aeval ![E₄ModP, E₆ModP]

@[simp]
public theorem evalE₄E₆ModP_X_zero :
    evalE₄E₆ModP (MvPolynomial.X 0 : MvPolynomial _ (ZMod p)) = E₄ModP := by
  simp [evalE₄E₆ModP]

@[simp]
public theorem evalE₄E₆ModP_X_one :
    evalE₄E₆ModP (MvPolynomial.X 1 : MvPolynomial _ (ZMod p)) = E₆ModP := by
  simp [evalE₄E₆ModP]

/-- Reducing coefficients commutes with evaluation at `E₄` and `E₆`. -/
public theorem evalE₄E₆ModP_map (P : MvPolynomial (Fin 2) (pLocalInt p)) :
    evalE₄E₆ModP (P.map pLocalInt.toZMod) = (evalE₄E₆IntSeries P).map pLocalInt.toZMod := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalE₄E₆ModP, evalE₄E₆IntSeries]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
      simp only [map_mul, hP]
      fin_cases i <;> simp [evalE₄E₆ModP, evalE₄E₆IntSeries, E₄ModP, E₆ModP]

/-! ### Injectivity in one fixed weight -/

/-- The `q`-expansion over `pLocalInt p` of the modular form attached to a weighted homogeneous
polynomial is its evaluation in power series. -/
theorem coe_evalE₄E₆IntAtWeight : (evalE₄E₆IntAtWeight n P : (pLocalInt p)⟦X⟧) =
      evalE₄E₆IntSeries (P : MvPolynomial (Fin 2) (pLocalInt p)) := by
  rw [← pLocalIntQExpansionAlgHom_evalE₄E₆Int, evalE₄E₆Int_eq_of_apply,
    pLocalIntQExpansionAlgHom_of]

/-- Evaluation at `E₄` and `E₆` modulo `p`, restricted to weighted homogeneous polynomials of
weight `n`. -/
@[expose] public def evalE₄E₆ModPAtWeight (n : ℕ) :
    E₄E₆WeightedHomogeneous n (ZMod p) →ₗ[ZMod p] (ZMod p)⟦X⟧ :=
  evalE₄E₆ModP.toLinearMap.comp (E₄E₆WeightedHomogeneous n (ZMod p)).subtype

@[simp]
public theorem evalE₄E₆ModPAtWeight_apply (P : E₄E₆WeightedHomogeneous n (ZMod p)) :
    evalE₄E₆ModPAtWeight n P = evalE₄E₆ModP (P : MvPolynomial (Fin 2) (ZMod p)) := rfl

private theorem eq_zero_of_evalE₄E₆ModP_eq_zero (hp : 5 ≤ p) {F : MvPolynomial (Fin 2) (ZMod p)}
    (hF : IsWeightedHomogeneous E₄E₆Weights F n) (hzero : evalE₄E₆ModP F = 0) : F = 0 := by
  obtain ⟨G, hGhom, rfl⟩ := exists_map_eq_of_isWeightedHomogeneous pLocalInt.toZMod_surjective hF
  have hdvd m : (p : pLocalInt p) ∣ coeff m (evalE₄E₆IntSeries G) :=
    pLocalInt.dvd_of_toZMod_eq_zero <| by
      simpa [evalE₄E₆ModP_map] using congr(coeff m $hzero)
  obtain ⟨g, hgmem, hpg⟩ := IsPLocalIntModularForm.exists_smul_eq_of_forall_dvd_coeff
    (evalE₄E₆IntSeries_mem hGhom) pLocalInt.natCast_ne_zero hdvd
  obtain ⟨H, hH⟩ := evalE₄E₆IntAtWeight_surjective hp ⟨g, hgmem⟩
  have hGH : G = (p : pLocalInt p) • (H : MvPolynomial (Fin 2) (pLocalInt p)) :=
    evalE₄E₆IntSeries_injective <| by simpa [← coe_evalE₄E₆IntAtWeight, hH] using hpg.symm
  simp [hGH, MvPolynomial.smul_eq_C_mul]

/-- Evaluation modulo `p` is injective on weighted homogeneous polynomials of a fixed weight.
This is the mod-`p` analogue of `evalE₄E₆Int_injective`. -/
public theorem evalE₄E₆ModPAtWeight_injective (hp : 5 ≤ p) :
    Function.Injective (evalE₄E₆ModPAtWeight (p := p) n) := fun P Q hPQ ↦
  Subtype.ext <| sub_eq_zero.mp <| eq_zero_of_evalE₄E₆ModP_eq_zero hp (sub_mem P.property
    Q.property)
    (by rw [map_sub, ← evalE₄E₆ModPAtWeight_apply, ← evalE₄E₆ModPAtWeight_apply, hPQ, sub_self])

theorem evalE₄E₆ModPAtWeight_inj (hp : 5 ≤ p) {P Q : E₄E₆WeightedHomogeneous n (ZMod p)} :
    evalE₄E₆ModPAtWeight n P = evalE₄E₆ModPAtWeight n Q ↔ P = Q :=
  (evalE₄E₆ModPAtWeight_injective hp).eq_iff

/-- Two weighted homogeneous polynomials of the same weight with the same evaluation modulo `p`
are equal. This is the unbundled form of `evalE₄E₆ModPAtWeight_inj`. -/
public theorem eq_of_evalE₄E₆ModP_eq (hp : 5 ≤ p) {P Q : MvPolynomial (Fin 2) (ZMod p)}
    (hP : IsWeightedHomogeneous E₄E₆Weights P n) (hQ : IsWeightedHomogeneous E₄E₆Weights Q n)
    (h : evalE₄E₆ModP P = evalE₄E₆ModP Q) : P = Q :=
  congrArg Subtype.val <|
    evalE₄E₆ModPAtWeight_injective hp (a₁ := ⟨P, hP⟩) (a₂ := ⟨Q, hQ⟩) h

/-- For `p ≥ 5`, every mod-`p` modular form of weight `k` is the evaluation of a polynomial that is
weighted homogeneous of weight `k`. This is the mod-`p` analogue of
`evalE₄E₆IntAtWeight_surjective`. -/
public theorem exists_isWeightedHomogeneous_of_mem_modPModularForms (hp : 5 ≤ p) {f : (ZMod p)⟦X⟧}
    (hf : f ∈ modPModularForms p n) : ∃ F : MvPolynomial (Fin 2) (ZMod p),
      IsWeightedHomogeneous E₄E₆Weights F n ∧ evalE₄E₆ModP F = f := by
  obtain ⟨g, F, hgF, hgf⟩ := hf
  obtain ⟨G, hG⟩ := evalE₄E₆IntAtWeight_surjective hp (k := n) ⟨g, F, hgF⟩
  refine ⟨(G : MvPolynomial (Fin 2) (pLocalInt p)).map pLocalInt.toZMod,
    fun d hd ↦ G.property fun h ↦ hd (by simp [MvPolynomial.coeff_map, h]), ?_⟩
  rw [evalE₄E₆ModP_map, ← hgf, ← coe_evalE₄E₆IntAtWeight, hG]

/-! ### The grading modulo `p - 1` -/

/-- The weights `(4, 6)` of `E₄` and `E₆`, read modulo `p - 1`. Multiplication by the Hasse
invariant preserves this coarser grading, since `hasseInvPoly` has weight `p - 1`. -/
public def E₄E₆WeightsModPSubOne (p : ℕ) : Fin 2 → ZMod (p - 1) := fun i ↦ (E₄E₆Weights i : ZMod
    (p - 1))

omit [Fact p.Prime] in
public theorem weight_E₄E₆WeightsModPSubOne (d : Fin 2 →₀ ℕ) : weight (E₄E₆WeightsModPSubOne p) d =
    ((weight E₄E₆Weights d : ℕ) : ZMod (p - 1)) := by
  grind [weight_apply, sum, E₄E₆WeightsModPSubOne, Nat.cast_sum]

/-- A weighted homogeneous polynomial of weight `n` is homogeneous of degree `n mod (p - 1)` for
the coarser grading. -/
public theorem isWeightedHomogeneous_modPSubOne {F : MvPolynomial (Fin 2) (ZMod p)}
    (hF : IsWeightedHomogeneous E₄E₆Weights F n) :
    IsWeightedHomogeneous (E₄E₆WeightsModPSubOne p) F (n : ZMod (p - 1)) := fun d hd ↦ by
  rw [weight_E₄E₆WeightsModPSubOne, hF hd]

end ModularForm
