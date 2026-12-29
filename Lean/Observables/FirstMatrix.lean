import FirstPhysical
import DirectTest

/-!
# Reconstruction and projection for matrix-valued plaquette differences
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.First
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YM.Next.Free (crossW motion motion_walk motion_zero knock_entry)
variable {β τ μ D : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {h : Fits M n} {A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ}
    {R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ}
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
variable {k : ℤ} {p : Setup l τ k} {B : Branch l M β τ F}
    {L : AngleSlot M → AngleSlot (fine l M) → ℝ}
    {u i j : Axis} {x : Site (fine l M)} {a b : Color}


def ink (a b : Color) (e : Axis) : ℂ := Vacuum.algebra (Pi.single e 1) a b

lemma ink_le (a b : Color) (e : Axis) : ‖ink a b e‖ ≤ 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases e <;>
    norm_num [ink,Vacuum.algebra,Pi.single_apply,Axis,Fin.ext_iff]

lemma expand_algebra (a b : Color) (v : Axis → ℝ) (t : ℝ) :
    Vacuum.algebra ((t/2) • v) a b =
      ∑ e : Axis, (t:ℂ)/2 * ink a b e * (v e:ℂ) := by
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    norm_num [ink,Vacuum.algebra,Pi.single_apply,
      show (0:Axis) ≠ 2 by decide,show (1:Axis) ≠ 2 by decide,show (2:Axis) ≠ 1 by decide,
      show (2:Axis) ≠ 0 by decide] <;> ring

lemma loop_matrix (p : Setup l τ k) (v : AngleSlot M → ℝ)
    (x : Site M) (i j : Axis) (a b : Color) :
    loopJet p v x i j a b =
      ∑ e : Axis, (p.t:ℂ)/2 * ink a b e * Complex.ofReal (diff v (((x,i),e),j)) := by
  simp only [loopJet,tangentAt,Matrix.add_apply,Matrix.neg_apply,expand_algebra,
    diff,Ward.Path.curl,feet,AnalyticHistory.tail,AnalyticHistory.axis,
    AnalyticHistory.color,Complex.ofReal_sub,Complex.ofReal_add,
    ← sum_neg_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [Torus.step,Prediction.d]
  ring

lemma face_matrix (p : Setup l τ k) (v : AngleSlot M → ℝ)
    (x : Site M) (i j e : Axis) :
    (Sensor.face x i j e).linear p v = Complex.ofReal (diff v (((x,i),e),j)) := by
  simp only [Sensor.linear,loopJet,component_add,component_neg,tangentAt,algebra_component p.pos,
    diff,Ward.Path.curl,feet,AnalyticHistory.tail,AnalyticHistory.axis,
    AnalyticHistory.color,Complex.ofReal_neg,Complex.ofReal_add,sub_eq_add_neg,Torus.step,Prediction.d]
  rfl

lemma incidence_eval (v : AngleSlot M) (z : Face M) :
    incidence z v = diff (Ward.Scalar.basis v) z := by
  have h (i : AngleSlot M) : (Pi.single i (1:ℝ) : Row M) v = Ward.Scalar.basis v i := by
    rw [Pi.single_apply,Ward.Scalar.basis]
    split <;> simp_all
  simp only [incidence,diff,Ward.Path.curl,Pi.sub_apply,Pi.add_apply,h]

def Aligned (B : Branch l M β τ F) (L : AngleSlot M → AngleSlot (fine l M) → ℝ) :=
  ∀ v z, diff (L v) z = diff (unrotated B) z v

lemma raw_delta (p : Setup l τ k) (h : Aligned B L) (v : AngleSlot M)
    (x : Site (fine l M)) (i j : Axis) (a b : Color) (u : Axis) :
    (Sensor.delta x i j a b u).linear p (L v) =
      ∑ e : Axis, (p.t:ℂ)/2 * ink a b e * (measured B u (((x,i),e),j) v : ℂ) := by
  simp only [Sensor.linear,loop_matrix,h _,← sum_sub_distrib,measured,shiftFace,
    feet,AnalyticHistory.tail,Pi.sub_apply,Complex.ofReal_sub,mul_sub]

def pick (z : Face M) (u : Axis) (d : Color) :=
  Sensor.delta (feet z) z.1.1.2 z.2 d
    (if d = 0 then selectCol z.1.2 else 1 - selectCol z.1.2) u

def paint (z : Face M) (d : Color) : ℂ :=
  if d = 0 then phase z.1.2 else secondPhase z.1.2

lemma paint_norm (z : Face M) (d : Color) : ‖paint z d‖ = 1 := by
  unfold paint secondPhase phase
  split_ifs <;> simp

lemma extract (p : Setup l τ k) (z : Face M) (u : Axis) (v : AngleSlot M) :
    (∑ d : Color, paint z d * (pick z u d).linear p (Ward.Scalar.basis v)) =
      (p.t:ℂ) * (rising u z v : ℂ) := by
  rcases z with ⟨⟨⟨x,i⟩,e⟩,j⟩
  have t : (p.t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.pos.ne'
  rw [Fin.sum_univ_two,rising,Pi.sub_apply,incidence_eval,incidence_eval,Complex.ofReal_sub]
  unfold shiftFace
  rw [← face_matrix p,← face_matrix p]
  simp only [paint,pick,Sensor.linear,component,feet,AnalyticHistory.tail,ite_true,
    one_ne_zero,ite_false]
  field_simp
  ring

#print axioms ink_le
#print axioms expand_algebra
#print axioms loop_matrix
#print axioms face_matrix
#print axioms incidence_eval
#print axioms raw_delta
#print axioms paint_norm
#print axioms extract

end YMCS.Descent.First
