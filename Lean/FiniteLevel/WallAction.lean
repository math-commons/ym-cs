import WallPrice
/-!
# Include the exact continuous cutoff in a self-adjoint time step
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Plane Vacuum Vacuum.Comparison
variable {N : Shape} {n : ℕ}

variable (β r : ℝ)

def factor (Y X : Links N) (v : Line N) :=
  across β r Y X v * (√(onSlice β r Y) * √(onSlice β r X))

lemma factor_reverse (Y X : Links N) (v : Line N) :
    factor β r Y X v = factor β r X Y v⁻¹ := by
  rw [factor,factor,across_reverse,mul_comm (√_)]

lemma factor_cont :
    Continuous (fun a : Links N × Links N × Line N => factor β r a.1 a.2.1 a.2.2) :=
  (across_cont β r).mul (((onSlice_cont β r).comp continuous_fst).sqrt.mul
    ((onSlice_cont β r).comp continuous_snd.fst).sqrt)

theorem factors (x : Fin (n+1) → Links N) (v : Fin (n+1) → Line N) :
    (∏ t, factor β r (x (finRotate _ t)) (x t) (v t)) =
      ∏ t, across β r (x (finRotate _ t)) (x t) (v t) * onSlice β r (x t) := by
  simp only [factor,prod_mul_distrib]
  congr 1
  rw [Equiv.prod_comp (finRotate (n+1)) (fun i => √(onSlice β r (x i))),
    ← prod_mul_distrib]
  simp_rw [Real.mul_self_sqrt (onSlice_nn β r _)]

variable [DecidableEq J] (W : Open (Links N) (Line N) J (upright N))

def weighted : Step (Links N) (Line N) J where
  run y x v := (factor β r y x v : ℂ) • (symmetric W).run y x v
  cont := (Complex.continuous_ofReal.comp (factor_cont β r)).smul (symmetric W).cont

lemma weighted_reverse (y x : Links N) (v : Line N) :
    ((weighted β r W).run y x v)ᴴ = (weighted β r W).run x y v⁻¹ := by
  simp only [weighted,conjTranspose_smul,symmetric_reverse,Complex.star_def,Complex.conj_ofReal]
  rw [factor_reverse]

theorem weighted_cycle (a : Orbit (Links N) (Line N) n) :
    (weighted β r W).circuit a =
      (↑(∏ t, across β r (a.1 (finRotate _ t)) (a.1 t) (a.2 t) * onSlice β r (a.1 t)) : ℂ) *
        W.walk a.1 a.2 := by
  rw [← rotate_trace W a,← factors]
  simp only [Step.circuit,weighted,Bridge.product_smul,trace_smul,smul_eq_mul,Complex.ofReal_prod]

#print axioms factor_reverse
#print axioms factor_cont
#print axioms factors
#print axioms weighted_reverse
#print axioms weighted_cycle

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
