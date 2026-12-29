import LoopMarkedHueRows
/-!
# Color projection preserves link interpolation prices
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Hue
open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Combined Combined.Axial
open Schur.Estimate LatticePaths Prediction Germ Stationary
open ScoreRows ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible YMCS.Marked.XJ.Match.Compatible.LocalLift
variable {l : ℕ+} {M : Shape} {β τ r c : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    {P : Potential l M} {S : EdgeRows l M} (rep : Representative B P S r c)
    {k : ℤ} {p : Setup l τ k} {H : ℝ}

def faceCopy (j : Axis) (w : Face M → ℝ) : Face M → ℝ :=
  fun i => if i.1.2 = j then w ((i.1.1,0),i.2) else 0

lemma link_price (j : Axis) (w : Row M) :
    ∑ i, |singleChannel j w i| ≤ ∑ i, |w i| := by
  simpa only [one_mul,singleChannel] using channel_weight (fun _ => 1) w (fun _ => zero_le_one) j

lemma link_rent (j : Axis) (w : Row M) (x : Site M) :
    rent p x AnalyticHistory.tail (singleChannel j w) ≤ rent p x AnalyticHistory.tail w := by
  have h := channel_weight (fun e => pointCost p x e.1) w
    (fun _ => (Real.exp_pos _).le) j
  simpa only [rent,AnalyticHistory.tail,singleChannel,mul_comm] using h

lemma face_rent (j : Axis) (w : Face M → ℝ) (x : Site M) :
    rent p x feet (faceCopy j w) ≤ rent p x feet w := by
  rw [rent,rent,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  refine sum_le_sum fun d _ => ?_
  have h := channel_weight (fun (e : Site M × Axis) => pointCost p x e.1)
    (fun z => w (z,d)) (fun _ => (Real.exp_pos _).le) j
  simpa only [feet,AnalyticHistory.tail,faceCopy,mul_comm] using h

#print axioms link_price
#print axioms link_rent
#print axioms face_rent
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
