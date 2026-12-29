import WilsonSpaceSourceUniform
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
/-!
# Finite spatial averages and translation on the continuum torus
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


open MeasureTheory.Measure

def areaLaw : Measure Area := addHaarMeasure ⊤
deriving IsAddHaarMeasure

instance : IsProbabilityMeasure areaLaw := IsProbabilityMeasure.mk addHaarMeasure_self

def avg (N : Shape) (f : Area → ℂ) (v : Area) :=
  ∑ x, f (chart N x + v) / (Fintype.card (Plane.Base N) : ℂ)

theorem avg_bound (N : Shape) (f : C(Area,ℂ)) (v : Area) :
    ‖avg N f v‖ ≤ ‖f‖ := by
  unfold avg
  exact (norm_sum_le _ _).trans (sample_card (N:=N)
    (f:=fun x => f (chart N x + v)) (fun _ => f.norm_coe_le_norm _))

theorem avg_perturb (N : Shape) {f g : Area → ℂ} (v u : Area)
    {M : ℝ} (e : ∀ x, ‖f (x+v) - g (x+u)‖ ≤ M) :
    ‖avg N f v - avg N g u‖ ≤ M := by
  simp only [avg,← sum_sub_distrib,← sub_div]
  exact (norm_sum_le _ _).trans (sample_card (N:=N)
    (f:=fun x => f (chart N x + v) - g (chart N x + u)) (fun _ => e _))

theorem avg_move (N : Shape) (f : Area → ℂ) (v : Plane.Base N) :
    avg N f (chart N v) = avg N f 0 := by
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ ?_
  intro x
  rw [show (Equiv.addRight v) x = x + v by rfl,map_add,add_zero]

#print axioms areaLaw
#print axioms avg_bound
#print axioms avg_perturb
#print axioms avg_move
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
