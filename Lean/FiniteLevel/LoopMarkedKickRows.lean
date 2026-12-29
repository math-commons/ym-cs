import LoopMarkedRootDisk
import WhiteningSeries

/-!
# Retaining the marked metric for the physical inverse square root
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {γ L₀ : ℝ} {hγ : 0 ≤ γ} {V : SeriesMat l M}

open YMCS.RowSubstitution
variable (disk₀ : RootDisk E t b hγ L₀ V) {ρ : ℝ} (hp : 0 < ρ)
    (room : ρ * L₀ ≤ 1) (a : 2*σ ≤ γ)
    {v : AngleSlot M → ℝ} (hv : ‖v‖ ≤ b) (B : CoreForm E t v)
    {J : Type} (p : J → Point (fine l M) 1)

lemma diam_rescale (Z : Set (Point (fine l M) 1)) :
    (1/l.val : ℝ) * diam Z ≤ diam (Ward.Path.resize (1/l.val) '' Z) := by
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  intro x hx y hy
  rw [le_div_iff₀ (by positivity),mul_comm,← Ward.Path.scaled (by positivity)]
  exact Metric.dist_le_diam_of_mem (Set.toFinite (Ward.Path.resize (1/l.val) '' Z)).isBounded
    (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)

lemma kick_location (j : ScoreRows.Letter l M) :
    Ward.Path.resize (1/l.val) (TwoFields.mark (TwoFields.corners l M) j) = ScoreRows.marks l M j := by
  cases j <;> rfl

include a in
lemma disk_cost (i : Slot l M) (A : Series (ScoreRows.Letter l M)) :
    cost (w (TwoFields.mark (TwoFields.corners l M)) (angleRate l hσ) {locate i.1.val.1}) A ≤
      cost (w (ScoreRows.marks l M) hγ {loc i}) A := by
  apply (SpatialCost.converges _ _).tsum_le_tsum _ (SpatialCost.converges _ _)
  intro n
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have d := diam_rescale ({locate i.1.val.1} ∪ TwoFields.mark (TwoFields.corners l M) ''
    (n.support : Set (ScoreRows.Letter l M)))
  rw [Set.image_union,Set.image_singleton,Set.image_image] at d
  simp_rw [kick_location] at d
  rw [mul_assoc]
  exact mul_le_mul a d (mul_nonneg (by positivity) Metric.diam_nonneg) hγ

def kickRow (V : SeriesMat l M) (ρ : ℝ) : JointLift l M :=
  fun i => if z : Slice.marked l M i.1 then 0 else highKick V ρ (⟨i.1,z⟩,i.2)

include disk₀ hp a room in
theorem kick_unit :
    UnitRows (TwoFields.corners l M) hσ
      (locate ∘ AnalyticHistory.tail) (kickRow V ρ) := by
  intro i
  unfold kickRow
  split
  · simp [zeroCost]
  rename_i h
  let j : Slot l M := (⟨i.1,h⟩,i.2)
  exact (disk_cost hσ a j _).trans ((kick_price disk₀.rows hp j).trans room)

#print axioms diam_rescale
#print axioms kick_location
#print axioms disk_cost
#print axioms kick_unit
end YMCS.Torus.WilsonLoop.Marked.Ball
