import SchurFrame
/-!
# Restoring the actual harmonic mean of each field after choosing a curl representative
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus hiding face
open ProbabilityTheory MeasureTheory
variable {L : ℕ+} {β : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : Schur.Cov (cube L)} {τ : ℝ} {J : E →L[ℝ] Config L}

lemma scalar_total (L : ℕ+) : (∑ x : Point L, scalar x) = 0 := by
  simp only [scalar,← Complex.re_sum,green_sum,Complex.zero_re]

lemma vector_total (L : ℕ+) (c : Fourier.Color) (i : Axis) :
    (∑ x : Point L, linkVector L c x i) = 0 := by
  rw [← inner_self_eq_zero (𝕜:=ℝ)]
  simp only [sum_inner,inner_sum,link_inner,and_self,if_true]
  apply sum_eq_zero
  intro x _
  refine (Fintype.sum_equiv (Equiv.subRight x) _ scalar (fun _ => rfl)).trans ?_
  exact scalar_total L

theorem section_mean (J : E →L[ℝ] Config L) (z : E) (c i : Axis) :
    mean (M:=cube L) (sectionMap J z) c i = 0 := by
  change (∑ x : Point L, ⟪whiten L (J z),linkVector L c x i⟫)/_ = 0
  rw [← inner_sum,vector_total,inner_zero_right,zero_div]

def gaugeMap (J : E →L[ℝ] Config L) : E →L[ℝ] Config L :=
  sectionMap J + (J - (ground (cube L)).comp J)

theorem gauge_eq (J : E →L[ℝ] Config L) (z : E) (c : Axis) (x : Point L) (i : Axis) :
    gaugeMap J z c x i = sectionMap J z c x i + mean (M:=cube L) (J z) c i := by
  change sectionMap J z c x i + (J z c x i - (J z c x i - mean (M:=cube L) (J z) c i)) = _
  rw [sub_sub_cancel]

theorem gauge_mean (J : E →L[ℝ] Config L) (z : E) (c i : Axis) :
    mean (M:=cube L) (gaugeMap J z - J z) c i = 0 := by
  rw [gaugeMap,add_apply,sub_apply,
    ContinuousLinearMap.comp_apply,mean_sub,mean_add,mean_sub,section_mean,mean_ground]
  ring

theorem gauge_flat (J : E →L[ℝ] Config L) (z : E) : flat (gaugeMap J z - J z) := by
  intro c x i j
  have g := section_flat J z c x i j
  simp only [face,Pi.sub_apply,gauge_eq] at g ⊢
  linarith only [g]

#print axioms scalar_total
#print axioms vector_total
#print axioms section_mean
#print axioms gauge_eq
#print axioms gauge_mean
#print axioms gauge_flat

end YMCS.Curvature.Block
