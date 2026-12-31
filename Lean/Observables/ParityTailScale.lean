import ParityTailGram
import JetShadeScale
/-!
# Microscopic beta and the covariance of a single high integration
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.Carry
open Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.HighForm.Series
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
variable {M N : Shape}
open Torus.WilsonLoop.Marked.Ball.Slot.PairSum (parent_gap)
local notation "siteGap" => Torus.WilsonLoop.Marked.Ball.Slot.PairSum.gap
namespace Transport
variable {F G : Frame r X z} {n : ℕ}
open YMCS.Descent.First Real
variable {q : Setup l τ 0} {C μ D : ℝ}
open Torus.Prediction Torus.ParityClover YMCS.Triple
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
variable {γ : ℝ}
end Transport
open Transport
namespace Linked
variable (t : Linked r X ρ initial h) (j : Fin (h.n+1))

def columnCurl (T : (t.edge j).Core) (k : Free l (t.edge j).w.M) (c : Axis) :=
  Assembly.Smoothing.MatrixData.diff (Transport.links (t.back 0 j (Fin.zero_le _) ((t.edge j).high T (Slice.pulse k c).ofLp)))

def highCov (T : (t.edge j).Core) :=
  Transport.gram (t.frame 0).scale (t.columnCurl j T)

theorem noise_scale :
    (t.frame 0).scale * (t.edge j).w.ε^2 = (l.val:ℝ) * (l.val:ℝ)^j.val := by
  have a : (t.frame 0).scale = (l.val:ℝ)^(j.val+1) * (t.frame (j.val+1)).scale := by
    rw [t.scale 0 (by omega),t.scale (j.val+1) j.isLt,← mul_assoc,← pow_add,
      Nat.add_sub_of_le j.isLt,Nat.sub_zero]
  have b : (t.frame (j.val+1)).scale * (t.edge j).w.ε^2 = 1 := by
    rw [← t.after j]
    exact ((t.edge j).w.step (t.edge j).d).scale
  rw [a,mul_assoc,b,mul_one,pow_succ']

theorem square_scale (C D : ℝ) :
    (t.frame 0).scale * (C / ((l.val:ℝ)^2)^j.val * ((t.edge j).w.ε * D))^2 =
    (l.val:ℝ) * C^2 * D^2 / ((l.val:ℝ)^j.val)^3 := by
  calc
    _ = ((t.frame 0).scale * (t.edge j).w.ε^2) * C^2 * D^2 / ((l.val:ℝ)^j.val)^4 := by
      rw [← pow_mul, Nat.mul_comm 2 j.val,pow_mul]
      ring
    _ = _ := by rw [t.noise_scale]; field_simp

#print axioms noise_scale
#print axioms square_scale
end Linked
end YMCS.Marked.XJ.Match.Compatible.Carry
end
