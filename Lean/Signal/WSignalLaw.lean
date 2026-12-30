import WSignalBump
/-!
# The exact temporal and spatial sampling law has mass one inside the trial box
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace
namespace Signal
open YMCS.Torus.Bridge YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
variable {θ : ℝ}
open YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
  YMCS.Torus.WilsonLoop.Time.Separation
variable {N : Shape} {f : Bump}

def ground (x : Placement N θ) : Site N := Plane.join x.2 x.1.val

lemma probability (v : 0 < f.total N) :
    ∑ x, sampleLaw f N θ x = 1 := by
  have n : (Momentum.length (N 2).val θ:ℝ) ≠ 0 := by
    have p : 0 < Momentum.length (N 2).val θ := by unfold Momentum.length; omega
    positivity
  have h : ∑ y, Time.Separation.weight f N y = 1 := by
    simp only [Time.Separation.weight,← sum_div]
    exact div_self v.ne'
  rw [Fintype.sum_prod_type]
  simp only [sampleLaw,Momentum.joint,← sum_div,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma support_sample (u : Support θ f) {L : ℕ} (e : ∀ j, (N j).val = L)
    (x : Placement N θ) (b : sampleLaw f N θ x ≠ 0) :
    ∀ j, (ground x j).val < Momentum.length L θ := by
  have h : f.price N x.2 ≠ 0 := fun g => b (by simp [sampleLaw,Momentum.joint,Time.Separation.weight,g])
  obtain ⟨y,z⟩ := u N x.2 h
  have y' : x.2.1.val < θ*L/4 := y.trans_eq (by rw [e 0])
  have z' : x.2.2.val < θ*L/4 := z.trans_eq (by rw [e 1])
  intro j
  fin_cases j
  · exact Nat.lt_succ_of_le (Nat.le_floor y'.le)
  · exact Nat.lt_succ_of_le (Nat.le_floor z'.le)
  change (↑x.1.val:ZMod (N 2).val).val < _
  rw [ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans_lt (x.1.isLt.trans_eq (by rw [e 2]))

#print axioms ground
#print axioms probability
#print axioms support_sample
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
