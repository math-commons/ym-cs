import StripLocal
import BackwardTest
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

def FrameTest (f : Test M) := ∀ g U, f.w (rotate g U) = f.w U

lemma face_frame (r : ℝ) (e : Site M × Axis) : FrameTest (badFace r e) := by
  intro g U
  simp only [badFace,Test.restrict,Set.indicator,Set.mem_setOf_eq,Test.sure,
    face_rotated,defect_frame]

lemma back_change (hs : 0 ≤ s) (U : Field (fine l M)) (f : Test M)
    {φ : Field M → Field M} (h : MeasurePreserving φ (prior M) (prior M)) :
    (Test.back (Cut.whole l M) hs f).w U =
      ∫ V, kernel l M s U (φ V) * f.w (φ V) ∂prior M := by
  have t := integral_map h.measurable.aemeasurable
    (((Test.joint_meas (Cut.whole l M) f s).comp
      (measurable_const (a := U) |>.prodMk measurable_id)).aestronglyMeasurable
      (μ := Measure.map φ (prior M)))
  rw [h.map_eq] at t
  simpa only [Test.back,Test.joint,Cut.K,Cut.whole,Function.comp_apply,Function.uncurry,
    id_eq,mul_one] using t

lemma FrameTest.back (hs : 0 ≤ s) (l : ℕ+) (h : FrameTest f) :
    FrameTest (Test.back (Cut.whole l M) hs f) := by
  intro g U
  rw [back_change hs _ f (rotations (cornersOf l M g))]
  simp only [kernel_covariant,h _ _,Test.back,Test.joint,Cut.whole,Cut.K,mul_one]

lemma back_noise (hs : 0 ≤ s) (U : Field (fine l M)) (f : Test M) :
    (Test.back (Cut.whole l M) hs f).w U =
      ∫ V, std s V / normal s ^ Fintype.card (Site M × Axis) *
        f.w (V * Vacuum.predict l M U) ∂prior M := by
  letI := right_haar
  have t : MeasurePreserving (fun V => V * Vacuum.predict l M U) (prior M) (prior M) := by
    unfold prior
    exact measurePreserving_mul_right _ _
  rw [back_change hs _ _ t]
  simp only [kernel,mul_inv_cancel_right]

theorem Sees.back (hs : 0 ≤ s) (l : ℕ+) {x : Site M} (h : Sees f x n) :
    Sees (Test.back (Cut.whole l M) hs f) (Cells.start l x) (l.val*n + 13*l.val) := by
  intro U V a
  rw [back_noise,back_noise]
  exact integral_congr_ae (Eventually.of_forall fun Z => congrArg (_ * ·) (h _ _ (a.push Z)))

end
end YMCS.Torus.Vacuum.Forest
