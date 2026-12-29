import LoopMarkedCrowd
/-!
# A spatial projection count for straight runs, stable at every rounding step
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
variable {N : Shape} {u : Fin n → Axis} {B : ℝ}

def hitsAxis (q : Fin n → Site N) (u : Fin n → Axis) (j : Axis) (x : ℕ) :=
  univ.filter (fun i => u i = j ∧ (q i j).val = x)

def Multiplicity (q : Fin n → Site N) (u : Fin n → Axis) (B : ℝ) : Prop :=
  ∀ j x, ((hitsAxis q u j x).card:ℝ) ≤ B

lemma counted {I : Type} [DecidableEq I] (s : Finset (Fin n)) (t : Finset I)
    (f : Fin n → I) (h : ∀ i ∈ s, f i ∈ t)
    (g : ∀ j ∈ t, ((s.filter (fun i => f i = j)).card : ℝ) ≤ B) :
    (s.card:ℝ) ≤ t.card * B := by
  have a := sum_fiberwise_of_maps_to (g:=f) h (fun _ => (1:ℝ))
  have k := sum_le_sum g
  simp only [sum_const,nsmul_eq_mul,mul_one] at a
  rw [a] at k
  simpa using k

theorem Multiplicity.site {q : Fin n → Site N} (g : Multiplicity q u B) (x : Site N) :
    (occupancy q x : ℝ) ≤ 3 * B := by
  rw [show (3:ℝ) = (univ (α:=Axis)).card by simp [Axis],occupancy]
  refine counted _ _ u (fun _ _ => mem_univ _) ?_
  intro j _
  refine le_trans ?_ (g j (x j).val)
  exact Nat.cast_le.mpr (card_le_card fun i hi => by
    obtain ⟨p,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,e,by rw [(mem_filter.mp p).2]⟩)

theorem Multiplicity.round (g : Multiplicity q u B) :
    Multiplicity (parents q) u (l.val*B) := by
  intro j x
  rw [← card_range l.val]
  let f (i : Fin n) := (q i j).val % l.val
  refine counted _ _ f (fun _ _ => mem_range.mpr (Nat.mod_lt _ l.pos)) ?_
  intro k _
  refine le_trans ?_ (g j (k + l.val*x))
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro i hi
  obtain ⟨h,e⟩ := mem_filter.mp hi
  obtain ⟨_,v,r⟩ := mem_filter.mp h
  change (parent l M (q i) j).val = x at r
  rw [YMCS.AnalyticHistory.Powers.parent_val] at r
  exact mem_filter.mpr ⟨mem_univ _,v,by rw [← e,← r]; exact (Nat.mod_add_div _ _).symm⟩

#print axioms counted
#print axioms Multiplicity.site
#print axioms Multiplicity.round
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

