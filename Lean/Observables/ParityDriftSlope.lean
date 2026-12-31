import ParityDriftSummable
/-!
# The scaled linear high coefficient and the same mixed coefficient
# in the physical log difference
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SeriesGradient ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {t z : ℝ} {k : ℤ}
    {V : SeriesMat l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}
    {G G₁ G₂ G₃ : JointSource l M}
open Conversion YMCS.AnalyticHistory Angular
open YMCS.Degrees YMCS.RootCount YMCS.Vertices YMCS.Occurrence
open YMCS.Torus.ParityClover.Bare
namespace Drift
open TwoFields
variable {m H ξ : ℝ} {s : Scale l m H}
    (a : TwoFields.Anchors s (TwoFields.corners l M) ξ G)
    {u : AngleSlot M → ℝ} {x : Slot l M → ℝ} {ε : ℝ}
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn
variable (hu : Propagation.Box u) (hx : Propagation.Box x)

def linear (G : JointSource l M) (ε : ℝ) (x : Slot l M → ℝ) (u : AngleSlot M → ℝ) :=
  ∑' i, if hi i = 1 then term G ε x u i else 0

def slope (G : JointSource l M) (ε : ℝ) (x : Slot l M → ℝ) (u : AngleSlot M → ℝ) (t : ℝ) :=
  ∑' i, graded G ε x u (fun i => lo i - 1) (fun i => hi i = 1 ∧ 0 < lo i) t i

def changeAt (G : JointSource l M) (ε : ℝ) (x : Slot l M → ℝ) (u : AngleSlot M → ℝ) (t : ℝ) :=
  ∑' i, graded G ε x u (fun i => hi i + lo i - 2) (fun i => 0 < lo i) t i

lemma change_zero : changeAt G ε x u 0 = slope G ε x u 0 := by
  apply tsum_congr
  intro i
  have p := positive i
  by_cases h : hi i = 1
  · simp [graded,h,show 1 + lo i - 2 = lo i - 1 by omega]
  by_cases k : 0 < lo i
  · simp [graded,h,k,show hi i + lo i - 2 ≠ 0 by omega]
  simp [graded,k]

lemma zero_term (i : Index l M) (h : 0 < lo i) :
    term G ε x 0 i = 0 := by
  have a := low_scale (u:=(0:AngleSlot M → ℝ)) (x:=x) (ε:=ε) (G:=G) 0 i
  simpa [h.ne'] using a

lemma fixed_term (i : Index l M) (h : lo i = 0) :
    term G ε x 0 i = term G ε x u i := by
  simpa [h] using low_scale (u:=u) (x:=x) (ε:=ε) (G:=G) 0 i

include hu hx

lemma scaled_sum (ht : |t| ≤ 1) :
    Summable (fun i => if hi i = 1 then term G ε x (t • u) i else 0) := by
  have e := graded_sum (G:=G) (ε:=ε) hu hx lo (fun i => hi i = 1) ht
  apply e.congr
  intro i
  by_cases p : hi i = 1 <;> simp [graded,p,low_scale]

theorem linear_difference (ht : |t| ≤ 1) :
    linear G ε x (t • u) - linear G ε x 0 = (t:ℂ) * slope G ε x u t := by
  have b := scaled_sum (G:=G) (ε:=ε) hu hx (by simp : |(0:ℝ)| ≤ 1)
  rw [zero_smul] at b
  rw [linear,linear,← (scaled_sum (G:=G) (ε:=ε) hu hx ht).tsum_sub b,slope,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [low_scale,graded]
  by_cases k : 0 < lo i
  · by_cases p : hi i = 1
    · simp only [p,k,and_self,ite_true,zero_term i k,sub_zero,← mul_assoc,← pow_succ',
        Nat.sub_add_cancel k]
    simp [p]
  have e : lo i = 0 := by omega
  rw [fixed_term (u:=u) i e]
  simp [e]

#print axioms change_zero
#print axioms linear_difference
end Drift
end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
end
