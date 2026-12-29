import RootGain
import AxialUniform
import ColumnMetric
/-! The rooted matrix is a gradient change of the smoothed link
matrix. We only insert it in the incoming gauge-invariant tensor. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory
namespace RootGauge
variable {l : ℕ+} {M N : Shape} {r a b V : ℝ}
    (o x : Site (fine l M)) (A : Links (fine l M) (Row M))

open YMCS.AnalyticHistory.Powers
variable {β τ D Z : ℝ} {F : Field (fine l M) → ℝ} {B : Branch l M β τ F}
    {P : Potential l M} {S : EdgeRows l M}

def lin (S : EdgeRows l M) (i : AngleSlot (fine l M)) : Row M := S i.1 i.2

def colors (S : EdgeRows l M) (k : Axis) : Links (fine l M) (Row M) :=
  fun x i => S (x,i) k

def based (S : EdgeRows l M) (e i : AngleSlot (fine l M)) : Row M :=
  adjusted e.1.1 (colors S i.2) i.1.1 i.1.2

def correction (S : EdgeRows l M) (e : AngleSlot (fine l M)) : Potential l M :=
  fun x k => cap e.1.1 (colors S k) x

lemma based_eq (e i : AngleSlot (fine l M)) :
    based S e i = correction S e i.1.1 i.2 + lin S i -
        correction S e (Torus.step i.1.1 i.1.2) i.2 := rfl

def kernelPrice (r Z D : ℝ) := gain r Z (D * faceStart r)

lemma kernel_nonneg (r : ℝ) (hz : 0 ≤ Z) (hd : 0 ≤ D) : 0 ≤ kernelPrice r Z D :=
  gain_nn r hz (by unfold faceStart; positivity)

variable (s : Representative B P S r (Z/l.val)) (f : Extension B r D)
include s
lemma colors_eq (k : Axis) :
    colors S k = Axial.turn (Axial.fieldAt B k) (fun y => P y k) := by
  funext y i
  exact components B P S s ((y,i),k)

include f
lemma bends (hr : 0 ≤ r) (k : Axis) :
    Axial.Bends (colors S k) r (D*faceStart r/l.val^2) := by
  intro x i j
  rw [colors_eq s,Axial.same_curl]
  refine (Axial.bend hr B f k x i j).trans_eq ?_
  unfold Ward.Path.ratio
  ring

theorem based_mass (hr : 0 ≤ r) (hz : 0 ≤ Z) (hd : 0 ≤ D)
    (e i : AngleSlot (fine l M)) :
    (1 + gap i.1.1 e.1.1 / l.val)^2 * mass l r i.1.1 (based S e i) ≤
      kernelPrice r Z D / l.val^2 * (1 + gap i.1.1 e.1.1)^2 :=
  gain_square e.1.1 i.1.1 (colors S i.2) hr hz (by unfold faceStart; positivity)
    (fun y j => s.row (y,j) i.2) (bends s f hr i.2) i.1.2

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
