import LoopTimeUnitDerivative
/-!
# The second norm derivative needs only the first operator domain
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

def cross (x y : E) (t : ℝ) := (⟪A.T t.toNNReal x,A.T t.toNNReal y⟫_ℂ).re

lemma cross_double (x y : E) (t : ℝ) :
    cross A x y t = (⟪A.T (t+t).toNNReal x,y⟫_ℂ).re := by
  have h : (t+t).toNNReal = t.toNNReal + t.toNNReal := by
    rcases le_total 0 t with p|p
    · exact Real.toNNReal_add p p
    simp [Real.toNNReal_of_nonpos p,Real.toNNReal_of_nonpos (add_nonpos p p)]
  rw [cross,h,A.law,A.symm _ _ y]

variable [CompleteSpace E] {x y : support A}

lemma cross_derivative (h : energyGraph (reduced A) x y) {t : ℝ} (p : 0 < t) :
    HasDerivAt (cross (reduced A) x y) (-2 * ‖(reduced A).T t.toNNReal y‖^2) t := by
  letI := InnerProductSpace.rclikeToReal ℂ (support A)
  have d := (heat_equation A h (add_pos p p)).scomp (h := fun s => s+s) t ((hasDerivAt_id' t).add (hasDerivAt_id' t))
  have k := d.inner ℝ (hasDerivAt_const t y)
  rw [inner_zero_right,zero_add,real_inner_smul_left,inner_neg_left,real_inner_eq_re_inner ℂ,
    RCLike.re_to_complex] at k
  have u := cross_double (reduced A) y y t
  rw [← u,cross,← RCLike.re_to_complex,inner_self_eq_norm_sq] at k
  simp only [Function.comp_def,real_inner_eq_re_inner ℂ,RCLike.re_to_complex] at k
  rw [show -2 * ‖(reduced A).T t.toNNReal y‖^2 =
    (1+1) * -‖(reduced A).T t.toNNReal y‖^2 by ring]
  exact k.congr_of_eventuallyEq (Eventually.of_forall fun s => cross_double (reduced A) x y s)

end Transfer

#print axioms Transfer.cross_double
#print axioms Transfer.cross_derivative

end YMCS.Torus.WilsonLoop.Time
