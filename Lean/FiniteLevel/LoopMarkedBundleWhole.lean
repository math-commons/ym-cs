import LoopMarkedBundle
import LoopMarkedContract
/-!
# Central credits leave the signed quotient and its normalization unchanged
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
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)

lemma bare_fix {K : Series (Var (fine l M) n)} (k : Bare K)
    (v : Slice.Slot l M → ℝ) (x : Var M n → ℂ) :
    ev (rowAt (tagged L (Fin n)) v x) K = ev (point (fine l M) (x ∘ Sum.inr)) K := by
  have e : rowAt (tagged L (Fin n)) v x ∘ Sum.inr = x ∘ Sum.inr :=
    funext (fun i => tagged_ext L v x i)
  exact (congrArg (ev (rowAt (tagged L (Fin n)) v x)) k.symm).trans
    (by rw [ev_cut,erase_low,e])

include src row in
theorem whole_credit {K R : Series (Var (fine l M) n)} {Z : Series (Var M n)}
    (k : Bare K) (w : Whole (includeLow _ _) (tagged L (Fin n)) R s E t b ε δ G Z) :
    Whole (includeLow _ _) (tagged L (Fin n)) (R + K) s E t b ε δ G Z := by
  refine ⟨w.1,fun r => ?_⟩
  have e : markMass (includeLow _ _) (tagged L (Fin n)) (R + K) s G ε δ r =
      markMass (includeLow _ _) (tagged L (Fin n)) R s G ε δ r := by
    apply integral_congr_ae
    filter_upwards [(Gibbs.cube (I:=Free l M) (volume : Measure Colour.Triple)
      (radius_positive src)).full] with X hX
    have u := tagged_unit (le_refl (rateOut s)) (rate_pos s).le L
      (fun _ : Fin n => locate 0) row.reads
    have h₁ := disk_row _ _ _ _ u _ _ (high_unit src.source X hX) r.unit
    have h₂ := disk_row _ _ _ _ u 0 _ (by intro; simp) r.unit
    rw [loaded,loaded,increment,increment,ev_eq _ h₁,map_add,ev_eq _ h₂,map_add]
    have f {x : Var (fine l M) n → ℂ} (dx : disk x) (Y : Series (Var (fine l M) n)) :
        evaluate (character _ dx) Y = ev x Y := rfl
    simp only [f,bare_fix k,add_sub_add_right_eq_sub]
  rw [e]
  exact w.2 r

#print axioms bare_fix
#print axioms whole_credit
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

