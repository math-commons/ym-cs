import LoopMarkedHueRent
/-!
# Incidence commutes with projecting and copying a single color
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

lemma incidence_color (x e : Site M × Axis) (a b d : Axis) :
    incidence ((x,a),d) (e,b) =
      if b = a then incidence ((x,0),d) (e,0) else 0 := by
  by_cases h : b = a
  · subst b
    simp [incidence,MatrixData.diff,YMCS.Ward.Path.curl,AnalyticHistory.color,AnalyticHistory.axis,
      feet,AnalyticHistory.tail,Pi.single_apply]
  simp [incidence,MatrixData.diff,YMCS.Ward.Path.curl,AnalyticHistory.color,AnalyticHistory.axis,
    feet,AnalyticHistory.tail,h]

lemma collapse (w : Face M → ℝ) (e : Site M × Axis) (b : Axis) :
    (∑ i : Face M, w i * incidence i (e,b)) =
    ∑ d, ∑ x, w ((x,b),d) * incidence ((x,0),d) (e,0) := by
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single b]
  · rw [incidence_color x e b b d,if_pos rfl]
  · intro a _ ne
    rw [incidence_color x e a b d,if_neg (Ne.symm ne),mul_zero]
  simp

lemma face_sum (j : Axis) (w : Face M → ℝ) (e : Site M × Axis) (b : Axis) :
    (∑ i : Face M, faceCopy j w i * incidence i (e,b)) =
      if b = j then ∑ i : Face M, w i * incidence i (e,0) else 0 := by
  rw [collapse,collapse]
  by_cases h : b = j <;> simp [faceCopy,h]

#print axioms collapse
#print axioms incidence_color
#print axioms face_sum
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
