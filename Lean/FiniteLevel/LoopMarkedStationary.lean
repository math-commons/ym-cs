import LoopMarkedMatrixActual
/-!
# The low rows of the fixed high representative act contractively on ordinary series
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
lemma embedded {K : Type} (f : J ↪ K) (Y : Series J) : ‖Y‖ ≤ ‖rename f Y‖ := by
  let g := fun a => ‖entry a (rename f Y)‖
  have e : Function.support g ⊆ Set.range (Finsupp.embDomain f) := by
    intro m h
    by_contra z
    exact h (by simp [g,rename_none _ _ _ z])
  refine (boundNorm (w (fun _ => ()) le_rfl {()}) Y).trans ?_
  refine le_trans ?_ (absolute (rename f Y)).2
  change _ ≤ ∑' m, g m
  rw [← (Finsupp.embDomain_injective f).tsum_eq e]
  simp [cost,w,g,rename_entry]

lemma read_substitution {K : Type} {S : K → Series J}
    (h : ∀ i, ‖S i‖ ≤ 1) {x : J → ℂ} {y : K → ℂ} (hx : disk x) (hy : disk y)
    (u : ∀ i, ev x (S i) = y i) (R : Series K) : ev x (subst R S) = ev y R := by
  apply AbsoluteComposition.eval (fun _ => ()) le_rfl Set.univ (fun _ => ()) R S
    (fun _ => Set.mem_univ _) _ (character x hx) (character y hy)
  · exact fun i => (u i).trans (Occurrence.point y hy i).symm
  intro i
  rw [YMCS.ImplicitRows.flat]
  exact h i

include row in
theorem stable_price (i : AngleSlot (fine l M)) : ‖D i‖ ≤ 1 := by
  have z := row.budget.unit _ _ _ _ i
  have k := (boundNorm _ _).trans ((still_cost (L i) _).trans z)
  rw [row.fixed] at k
  exact (embedded (lowTag l M) (D i)).trans k

#print axioms embedded
#print axioms read_substitution
#print axioms stable_price
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
