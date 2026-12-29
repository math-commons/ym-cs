import LoopMarkedRates
/-!
# A closed one-step bootstrap for the mixed part of the conditional logarithm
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
variable {σ : ℝ} (hσ : 0 ≤ σ)
    (q : Fin n → Site (fine l M))
    (o : Site (fine l M))
variable {N : Shape} {w₁ y : ℝ}
    {T : Series (Var (fine l M) n)}
    {C : Fin n → Chart (fine l M) t b}
    (a c : Fin n → Color)
variable (cm : MatrixPrice l hσ q C w₁) (hy : 0 < y)
    (rt : MixedPrice l hσ q T (y*w₁))
    {ρ : ℝ} {U : Fin n → Model l M ε δ} {Z : Series (Var M n)}
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
variable (stage : Stage M (fine l M) t b D) (d : Quarter hσ D)
    (z : SingleChart t) (ht : 0 < t) (hl : 2 ≤ l.val) (slow : 24*σ ≤ l.val)
    (ws : 0 ≤ w₁) (ty : y ≤ 1) (wide : 4 * price2 s δ * ε^2 ≤ y)

def IncidentAt (s : Scale l m H) (ε δ : ℝ) (C : Fin n → Chart (fine l M) t b)
    (a c : Fin n → Color) (q : Fin n → Site (fine l M)) (hσ : 0 ≤ σ)
    (T : Series (Var (fine l M) n)) (y : ℝ) (Z : Series (Var M n)) : Prop :=
  Incident (outSite (locate ∘ q)) hσ (labels M) q Z
    (rateBill hσ (inSite (locate ∘ q)) (families (packed C a c) (Parcel.list T y) y)
      (labels _) q s ε δ)

include cm rt hy hb stage d z ht hl slow ws ty wide in
theorem mixed_return
    (forms : ∀ v, ‖v‖ ≤ b → Nonempty (CoreForm E t v))
    (g : Whole (includeLow _ _) (tagged L (Fin n)) (live C a c T) s E t b ε δ G Z)
    (f : IncidentAt s ε δ C a c q hσ T y Z) :
    MixedPrice l hσ (parents q) (carry D T Z) (y*w₁) := by
  have k := whole_marks hb forms (live_off C a c rt.1) g
  refine ⟨carry_inherited stage.row (Stage.at_zero hb stage z ht) rt.1 k,fun i => ?_⟩
  refine (carry_return hσ q hl slow d rt.1 f i).trans ?_
  have v := mul_le_mul_of_nonneg_right wide ws
  have e := tariff2 hσ q a c cm hy rt s ε δ ty i
  linarith only [v,e,rt.2 i]

#print axioms IncidentAt
#print axioms mixed_return
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

