import WatchIntegral
import FacetHistory
/-!
# Taking the polynomial cutoff limit with spatial histories
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

variable {L : Type} (B : Choices (Plane.Links N) L)
variable (f : Fin (n+1) → L)

def answer (β : ℝ) (k : ℕ) (x : Base N) (z : ℂ) :=
  ∫ b, event e B f b * (change e β x z b * density β k b.1) ∂lawSample N

lemma answer_limit (d : NoSelf N) (p : 0 ≤ β) (k : ℕ) (x : Base N) (z : ℂ) :
    Tendsto (fun j => ∫ b, numbered e B f β j k x z b ∂lawSample N)
      atTop (𝓝 (answer e B f β k x z)) := by
  let C := ∏ t : Fin (n+1), ∏ _ : Plane.Edge N,
    Real.exp (β * (1+Real.cosh (timed t z).re))
  have a : Continuous (fun b : Sample N => C * ‖(dirac b.1).det ^ k‖) :=
    continuous_const.mul ((dirac_continuous.matrix_det.pow k).comp continuous_fst).norm
  apply tendsto_integral_of_dominated_convergence
    (bound:=fun b => C * ‖(dirac b.1).det ^ k‖)
  · exact fun j => ((numbered_sep e B f p j k x).cont z).aestronglyMeasurable
  · exact a.integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro j
    refine Eventually.of_forall fun b => ?_
    rw [numbered,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (event_le e B f b)).trans ?_
    rw [perturbed,norm_mul]
    have y : ‖block e β j x z b‖ ≤ C := by
      simp only [block,C,norm_prod]
      refine prod_le_prod (fun _ _ => prod_nonneg (fun _ _ => norm_nonneg _))
        (fun i _ => prod_le_prod (fun _ _ => norm_nonneg _) fun t _ => ?_)
      exact poly_bound p _ (deformed_bound _ _ _ _ _ _ _)
    exact mul_le_mul y (frozen_bound e p j k b) (norm_nonneg _) ((norm_nonneg _).trans y)
  exact Eventually.of_forall fun s => (pointwise e d p k x z s).const_mul (event e B f s)


def dates := List.ofFn fun i => Layer.ofPlane e i _ (B.cont (f i)) (B.size (f i))

lemma on_dates (U : Field N) : Layer.eval (dates e B f) U = history e B f U := by
  simp only [dates,Layer.eval,List.map_ofFn,List.prod_ofFn,Layer.ofPlane,
    Function.comp_apply,history,watch]

lemma unmarked (β : ℝ) (k : ℕ) (x : Base N) :
    answer e B f β k x 0 = Pulse.sample β k (history e B f) := by
  simp only [answer,change,sub_self,mul_zero,Complex.exp_zero,prod_const_one,one_mul,event]
  rw [lawSample,integral_fun_fst (f:=fun U => history e B f U * density β k U)]
  simp [Pulse.sample,mul_comm]

#print axioms answer_limit
#print axioms on_dates
#print axioms unmarked

end Watch
end YMCS.Torus.WilsonLoop.Time
