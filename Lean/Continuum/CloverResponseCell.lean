import CloverResponsePairSum
/-! A symmetric local Wilson density in the same transported stencil as the six clovers. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

def cell (x : Site N) (U : Field N) : ℂ :=
  -((∑ i : Axis, plaquettes (blades U x i) : ℝ) : ℂ)

lemma cell_cont (x : Site N) : Continuous (cell x) := by
  have a (i : Axis) (t : Corners) : Continuous (fun U => blades U x i t) :=
    leaf_continuous _ _ _ _ _
  have p (i : Axis) : Continuous (fun U => plaquettes (blades U x i)) :=
    (continuous_finsetSum _ fun t _ =>
      (show Continuous loss from continuous_const.sub
        YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.continuous_half).comp
          (a i t)).div_const _
  exact (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun i _ => p i)).neg

lemma cell_total (N : Shape) :
    heatSource (N:=N) = fun U => ∑ x : Site N, cell x U := by
  funext U
  simp only [cell,sum_neg_distrib,← Complex.ofReal_sum,sum_plaquettes,heatSource]

lemma cell_slide (v x : Site N) (U : Field N) :
    cell x (slide v U) = cell (addr v x) U := by
  simp only [cell,plaquettes,blades,leaf,path_slide,face_slide,addr_back]

def cloverCorrection (β : ℝ) (x : Site N) (U : Field N) :=
  (β:ℂ) * ((∑ i : Axis, residual (blades U x i) (blades U x i) : ℝ) : ℂ)

theorem cell_identity (β : ℝ) (x : Site N) (U : Field N) :
    (∑ i, Y β U x (diag i)) + cloverCorrection β x U = (-2*(β:ℂ))*cell x U := by
  simp only [component_eq,← Finset.mul_sum,← Complex.ofReal_sum]
  change (β:ℂ) * ((∑ i, component (blades U x i) (blades U x i) : ℝ) : ℂ) + _ = _
  simp only [component,sum_sub_distrib,sum_add_distrib,cloverCorrection,cell,
    Complex.ofReal_add,Complex.ofReal_sub]
  ring

end YMCS.Marked.Replicas
end
