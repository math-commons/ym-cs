import ParityClipLaw
import ParityDualCovariance
/-!
# Eliminating auxiliary tags from complex covariances on a background
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Cells
open YMCS.Curvature.Jet YMCS.Vertices

variable {l : ℕ+} {M : Shape} (P : Parameters)
variable {n : ℕ}
theorem clip_complex (f : Modes l M → ℂ) :
    (∫ Z : WithTags l M n, f (BoundMarks.highClip P Z) ∂gaussian (Free l M ⊕ Fin n) P) =
      ∫ X, f X ∂gaussian (Free l M) P := by
  have r := div_pos (P.tp.trans_le P.td) P.tp
  let ν := Conditioned.law (volume : Measure Colour.Triple) (P.δ/P.t)
  letI : IsProbabilityMeasure ν := Conditioned.prob _ r
  have h := measurePreserving_sumPiEquivProdPi (X:=fun _ : Free l M ⊕ Fin n => Colour.Triple)
    (fun _ => ν)
  have t := h.integral_comp' (fun z => f z.1)
  rw [integral_fun_fst,probReal_univ,one_smul] at t
  refine Eq.trans (integral_congr_ae ?_) t
  filter_upwards [clip_ae (n:=n) (l:=l) (M:=M) P] with Z a
  exact congrArg f a


theorem clip_covariance (f g : Modes l M → ℂ) :
    covariance (gaussian (Free l M ⊕ Fin n) P)
      (fun Z => f (BoundMarks.highClip P Z)) (fun Z => g (BoundMarks.highClip P Z)) =
    covariance (gaussian (Free l M) P) f g := by
  rw [YMCS.Curvature.Jet.covariance,YMCS.Curvature.Jet.covariance,clip_complex (n:=n) P f,clip_complex (n:=n) P g,
    clip_complex (n:=n) P (fun Y => f Y * g Y)]

#print axioms clip_complex
#print axioms clip_covariance
end YMCS.Torus.ParityClover.Bare
end
