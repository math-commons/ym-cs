import LoopMarkedClamp
/-!
# Interpolated probes from the local conditioned chart only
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
structure Model (l : ℕ+) (M : Shape) (ε δ : ℝ) where
  U : Modes l M → SU
  cont : Continuous U
  p : Map (Free l M)
  turns : Covariant (δ/ε) (fun X => (U X).val)
  linear : HasRow ε U p

lemma box_act (g : SU) (X : Modes l M) {r : ℝ} (h : X ∈ Gibbs.box (Free l M) r) :
    act g X ∈ Gibbs.box (Free l M) r := by
  rw [box_balls] at h ⊢
  intro i
  simpa [act] using h i

lemma zero_mem (l : ℕ+) (M : Shape) {r : ℝ} (h : 0 < r) :
    (0:Modes l M) ∈ Gibbs.box (Free l M) r := by
  rw [box_balls]
  intro i
  simpa using h.le

theorem model_of_chart {U : Modes l M → SU} {p : Map (Free l M)}
    (h : 0 < δ/ε) (hc : ContinuousOn U (Gibbs.box (Free l M) (δ/ε)))
    (cov : Covariant (δ/ε) (fun X => (U X).val)) (g : HasRow ε U p) :
    ∃ V : Model l M ε δ, V.p = p ∧
      ∀ X ∈ Gibbs.box (Free l M) (δ/ε), V.U X = U X := by
  obtain ⟨V,k,u,w⟩ := extend_curve h hc
  refine ⟨⟨V,k,p,?_,g.turns,?_⟩,rfl,u⟩
  · intro a ha X hX
    dsimp only
    rw [u _ (box_act a X hX),u X hX]
    exact cov a ha X hX
  intro X
  obtain ⟨r,j⟩ := g.jet X
  refine ⟨?_,fun a b => (j a b).congr_of_eventuallyEq ?_⟩
  · simp only [zero_smul]
    rw [u _ (zero_mem l M h)]
    simpa only [zero_smul] using r
  filter_upwards [w X] with z hz
  rw [hz]

#print axioms box_act
#print axioms zero_mem
#print axioms model_of_chart
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
