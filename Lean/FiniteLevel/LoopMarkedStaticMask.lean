import LoopMarkedStatic
/-!
# Exact commutation with tag masks and with the zero-angle projection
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

lemma transport_masks (S : AngleSlot N' → Series (AngleSlot N))
    (B : Set (Fin n)) (x : Var N n → ℂ) :
    transport S (mask (Sum.inr '' B) x) = mask (Sum.inr '' B) (transport S x) := by
  have e : mask (Sum.inr '' B) x ∘ Sum.inl = x ∘ Sum.inl := by
    funext j; simp [mask]
  funext j
  cases j <;> simp [transport,e,mask]

lemma transport_zero (zero : ∀ j, ev 0 (S j) = 0) (x : Var N n → ℂ) :
    transport S (mask (angular _ _) x) = mask (angular _ _) (transport S x) := by
  have e : mask (angular _ _) x ∘ Sum.inl = (0 : AngleSlot N → ℂ) := by
    funext j; simp [angular,mask]
  funext j
  cases j <;> simp only [transport,e,zero,Sum.elim_inl,Sum.elim_inr] <;> simp [mask,angular]

lemma tags_eq (N : Shape) (n : ℕ) : tags N n = Sum.inr '' (Set.univ : Set (Fin n)) := by
  ext j
  cases j <;> simp [tags,unionAt,labels,tagSet]

lemma static_free (B : Set (Var N n)) (B' : Set (Var N' n))
    (e : ∀ x, transport S (mask B x) = mask B' (transport S x))
    (h : ∀ j, ‖S j‖ ≤ 1) (off : cut B' R = 0) : cut B (subst R (static n S)) = 0 := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with x hx
  change ev (rc x) _ = ev (rc x) _
  have g := rc_unit hx
  rw [ev_cut,static_read h (mask_disk _ g),e,← ev_cut,off,
    ev_eq _ (transport_disk h g),map_zero,ev_eq _ g,map_zero]

lemma static_touch (h : ∀ j, ‖S j‖ ≤ 1) (R : Series (Var N' n)) (i : Fin n) :
    touch (labels N i) (subst R (static n S)) = subst (touch (labels N' i) R) (static n S) := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with x hx
  change ev (rc x) _ = ev (rc x) _
  have g := rc_unit hx
  rw [ev_touch _ _ g,static_read h g,static_read h (mask_disk _ g),static_read h g,
    ev_touch _ _ (transport_disk h g)]
  rw [show transport S (mask (labels N i) (rc x)) = mask (labels N' i)
    (transport S (rc x)) from transport_masks S {i} _]

#print axioms transport_masks
#print axioms transport_zero
#print axioms static_free
#print axioms static_touch
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

