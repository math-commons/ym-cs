import LoopMarkedCarryReturn
/-!
# Assign each mixed monomial once to an incident tag, regardless of how many other tags occur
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
variable {N : Shape} (T : Series (Var N n)) (y : ℝ)
namespace Parcel

def owner (k : Var N n →₀ ℕ) : Option (Fin n) :=
  if z : ∃ i, ¬ misses (labels N i) k then some z.choose else none

def part (T : Series (Var N n)) (i : Fin n) :=
  retain (fun k => owner k = some i) T

lemma claims {k : Var N n →₀ ℕ} {i : Fin n} (h : owner k = some i) :
    ¬ misses (labels N i) k := by
  unfold owner at h
  split at h
  · rename_i z
    obtain rfl := Option.some.inj h
    exact z.choose_spec
  contradiction

lemma blank {k : Var N n →₀ ℕ} (h : owner k = none) : misses (tags N n) k := by
  unfold owner at h
  split at h
  · contradiction
  rename_i g
  rintro j hj ⟨i,_,hi⟩
  exact g ⟨i,fun e => e j hj hi⟩

lemma reduce (i : Fin n) :
    part T i = retain (fun k => owner k = some i) (touch (labels N i) T) := by
  apply YMCS.Degrees.same
  intro k
  rw [part,retain_entry,retain_entry,touch_entry]
  by_cases h : owner k = some i
  · rw [if_pos h,if_pos h,if_neg (claims h)]
  rw [if_neg h,if_neg h]

theorem merge (h : cut (tags _ _) T = 0) : ∑ i, part T i = T := by
  apply YMCS.Degrees.same
  intro k
  rw [show entry k (∑ i, part T i) = ∑ i, entry k (part T i) from
    map_sum (projection k) _ _]
  simp only [part,retain_entry]
  cases e : owner k with
  | some i => simp
  | none =>
    have g := congrArg (entry k) h
    rw [cut,retain_entry,if_pos (blank e),
      show entry k (0 : Series (Var N n)) = 0 from map_zero (projection _)] at g
    simp [g]

#print axioms reduce
#print axioms merge
end Parcel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

