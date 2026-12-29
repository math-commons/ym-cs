import LoopMarkedRecurFree
/-!
# The stationary substitution leaves all external tag coordinates fixed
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
variable {N N' : Shape} {S : AngleSlot N' → Series (AngleSlot N)}
    (stage : Stage N N' t b S)
    {R : Series (Var N' n)} {Z : Series (Var N n)}

def static (n : ℕ) (S : AngleSlot N' → Series (AngleSlot N)) :
    Var N' n → Series (Var N n) :=
  Sum.elim (fun j => rename (includeLow _ _) (S j)) (fun i => atom (degree N i) 1)

def transport (S : AngleSlot N' → Series (AngleSlot N)) (x : Var N n → ℂ) : Var N' n → ℂ :=
  Sum.elim (fun j => ev (x ∘ Sum.inl) (S j)) (x ∘ Sum.inr)

lemma static_eval {x : Var N n → ℂ} (hx : disk x) (i : Var N' n) :
    ev x (static n S i) = transport S x i := by
  cases i with
  | inl j =>
    change ev x (rename _ _) = _
    rw [rename_ev]; rfl
  | inr j =>
    change ev x (atom _ _) = _
    rw [ev_eq _ hx,read_atom,degree,Occurrence.point,mul_one]
    rfl

lemma static_bound (h : ∀ j, ‖S j‖ ≤ 1) (i : Var N' n) : ‖static n S i‖ ≤ 1 := by
  cases i with
  | inl j =>
    have u := rename_price (includeLow (AngleSlot N) (Fin n)) (S j)
      (fun _ => ()) (fun _ => ()) (fun _ => rfl) le_rfl {()}
    rw [YMCS.ImplicitRows.flat,YMCS.ImplicitRows.flat] at u
    exact u.trans (h j)
  | inr j => simp [static,norm_atom]

lemma transport_disk (h : ∀ j, ‖S j‖ ≤ 1) {x : Var N n → ℂ} (hx : disk x) :
    disk (transport S x) := by
  intro i
  rw [← static_eval hx]
  exact (contract (character _ hx) (static _ S i)).trans (static_bound h i)

lemma static_read (h : ∀ j, ‖S j‖ ≤ 1) {x : Var N n → ℂ} (hx : disk x)
    (R : Series (Var N' n)) : ev x (subst R (static n S)) = ev (transport S x) R :=
  read_substitution (static_bound h) hx (transport_disk h hx) (static_eval hx) R

open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
include stage hb in
lemma Stage.at_zero (z : SingleChart t) (ht : 0 < t) (j : AngleSlot N') :
    ev 0 (S j) = 0 := by
  obtain ⟨y,r,f,e⟩ := stage.read 0 (by simpa using hb.le)
  have eq : y = 0 := by
    rw [exp_zero,stage.one] at f
    rw [← decode_low z ht y (r.trans stage.room),f,
      ← exp_zero t,decode_low z ht _ (by simp)]
  simpa [eq,rc_zero] using e j

#print axioms static_bound
#print axioms static_read
#print axioms Stage.at_zero
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

