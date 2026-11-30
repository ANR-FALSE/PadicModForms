/-
Copyright (c) 2026 Riccardo Brasca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear independence: scalar extension for functions and power series

## Main results

* `linearIndependent_algebraMap_comp` and `PowerSeries.linearIndependent_map`: over a field `A`,
  linear independence of a family of `A`-valued functions, resp. of power series, is preserved by
  extension of scalars to an `A`-algebra `B`, since `B` is free as an `A`-module.

-/

public section

open Function Module LinearMap

open scoped PowerSeries

variable {A B : Type*}

/-! ### Coefficients of power series -/

section CoeffPi

variable {R : Type*} [Semiring R]

/-- The `R`-linear map sending a power series to its family of coefficients. -/
noncomputable def PowerSeries.coeffPi : PowerSeries R →ₗ[R] ℕ → R :=
  pi fun n ↦ coeff n

theorem PowerSeries.coeffPi_injective : Injective (coeffPi (R := R)) :=
  fun _ _ hpq ↦ ext fun n ↦ congrFun hpq n

end CoeffPi

/-! ### Base change -/

section Pi

variable [Field A] [Ring B] [Algebra A B]

/-- A family of `A`-valued functions that is linearly independent over a field `A` stays linearly
independent after extending the scalars to an `A`-algebra `B`. -/
theorem linearIndependent_algebraMap_comp {X κ : Type*} (v : κ → X → A)
    (hv : LinearIndependent A v) : LinearIndependent B (fun k ↦ algebraMap A B ∘ v k) := by
  let e := Basis.ofVectorSpace A B
  have H (z : B) (a : A) (j) : e.repr (z * algebraMap A B a) j = e.repr z j * a := by
    rw [← Basis.coord_apply, ← Algebra.commutes, ← Algebra.smul_def, map_smul]
    simp [Basis.coord_apply, mul_comm]
  refine linearIndependent_iff'.2 fun s g hg k hk ↦ e.repr.injective (Finsupp.ext fun j ↦ ?_)
  have hrel : ∑ k ∈ s, e.repr (g k) j • v k = 0 := funext fun x ↦ by
    simpa [H, mul_comm] using congr(e.coord j ($hg x))
  simpa using linearIndependent_iff'.1 hv s _ hrel k hk

/-- A linearly independent family of power series over a field `A` remains linearly independent
after extending the coefficients to an `A`-algebra `B`. -/
theorem PowerSeries.linearIndependent_map {κ : Type*} (v : κ → A⟦X⟧)
    (hv : LinearIndependent A v) : LinearIndependent B (fun i ↦ (v i).map (algebraMap A B)) :=
  .of_comp coeffPi <| linearIndependent_algebraMap_comp _ <|
    hv.map' coeffPi (ker_eq_bot_of_injective coeffPi_injective)

end Pi
