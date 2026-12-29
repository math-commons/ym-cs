import LoopMarkedCarry
/-!
# One algebraic recurrence for matrix sources, mixed activities and central credits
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

def live (C : Fin n → Chart N t b) (a c : Fin n → Color) (R : Series (Var N n)) :=
  (∑ i, packed C a c i) + R

def bundle (C : Fin n → Chart N t b) (a c : Fin n → Color) (R K : Series (Var N n)) :=
  live C a c R + K

variable (C : Fin n → Chart N' t b) (a c : Fin n → Color)

lemma live_off (r : Inherited R) : cut (tags _ _) (live C a c R) = 0 := by
  rw [live,cut_add,r.1,add_zero]
  exact pack_all _ _ _

include hb in
lemma pack_transfer {x : Var N n → ℂ} (hx : disk x) (i : Fin n) :
    ev x (packed (stage.pull ∘ C) a c i) = ev (transport S x) (packed C a c i) := by
  rw [ev_packed _ _ _ _ hx,ev_packed _ _ _ _ (transport_disk stage.row hx),
    Function.comp_apply,Stage.source _ _ hb]
  have k : disk (x ∘ Sum.inl) := fun j => hx (.inl j)
  have v : disk (transport S x ∘ Sum.inl) := fun j => transport_disk stage.row hx (.inl j)
  rw [read_substitution stage.row k v (fun _ => rfl)]
  rfl

include hb in
theorem bundle_next (R K : Series (Var N' n)) (Z : Series (Var N n)) :
    bundle (stage.pull ∘ C) a c (carry S R Z) (credit S K Z) =
    Z + subst (bundle C a c R K) (static n S) := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with u hu
  change ev (rc u) _ = ev (rc u) _
  have g := rc_unit hu
  have f := transport_disk stage.row g
  have p (i) := pack_transfer hb stage C a c g i
  rw [bundle,live,carry,credit,deposit,ev_eq _ g,ev_eq _ g,map_add,map_add,map_add,map_add,map_add,
    map_sum,show ∑ i, evaluate (character _ g) (packed (stage.pull ∘ C) a c i) =
      ∑ i, evaluate (character _ f) (packed C a c i) from sum_congr rfl (fun i _ => p i)]
  have e (T : Series (Var N' n)) : evaluate (character _ g) (subst T (static n S)) =
      evaluate (character _ f) T := static_read stage.row g T
  simp only [e,bundle,live,map_add,map_sum,touch,map_sub]
  abel

#print axioms live_off
#print axioms pack_transfer
#print axioms bundle_next
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

