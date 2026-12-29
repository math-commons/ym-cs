import LoopMarkedStaticMask
/-!
# Split off the zero-angle increment and retain exactly the mixed incoming activity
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

def carry (S : AngleSlot N' → Series (AngleSlot N)) (R : Series (Var N' n))
    (Z : Series (Var N n)) := subst R (static n S) + touch (angular N n) Z

def deposit (Z : Series (Var N n)) := cut (angular N n) Z

lemma cut_blank (B : Set J) : cut B 0 = 0 := by
  apply YMCS.Degrees.same
  intro i
  rw [cut,retain_entry,show entry i (0 : Series J) = 0 from map_zero (projection _),ite_self]

lemma cut_drop (B : Set J) (Y : Series J) : cut B (touch B Y) = 0 := by
  apply YMCS.Degrees.same
  intro i
  rw [cut,retain_entry,touch_entry,show entry i (0 : Series J) = 0 from map_zero (projection _)]
  split <;> simp_all

lemma cut_twice (B : Set J) (Y : Series J) : cut B (cut B Y) = cut B Y := by
  apply YMCS.Degrees.same
  intro i
  simp only [cut,retain_entry]
  split <;> simp

theorem carry_inherited (h : ∀ j, ‖S j‖ ≤ 1) (zero : ∀ j, ev 0 (S j) = 0)
    (r : Inherited R) (z : cut (tags N n) Z = 0) : Inherited (carry S R Z) := by
  have same : ∀ x : Var N n → ℂ, transport S (mask (tags _ _) x) =
      mask (tags _ _) (transport S x) := by
    intro x
    rw [tags_eq,tags_eq,transport_masks]
  constructor
  · rw [carry,cut_add,static_free _ _ same h r.1,zero_add,cut_touch,z,touch,cut_blank,sub_self]
  rw [carry,cut_add,static_free _ _ (transport_zero zero) h r.2,cut_drop,zero_add]

def Bare (K : Series (Var N n)) : Prop := cut (angular N n) K = K

def credit (S : AngleSlot N' → Series (AngleSlot N)) (K : Series (Var N' n))
    (Z : Series (Var N n)) := subst K (static n S) + deposit Z

lemma credit_bare {K : Series (Var N' n)} (h : ∀ j, ‖S j‖ ≤ 1) (k : Bare K)
    (Z : Series (Var N n)) : Bare (credit S K Z) := by
  have f : cut (angular N n) (subst K (static n S)) = subst K (static n S) := by
    apply YMCS.Degrees.germ_ext
    filter_upwards with x hx
    change ev (rc x) _ = ev (rc x) _
    have g := rc_unit hx
    rw [ev_cut,static_read h (mask_disk _ g),static_read h g,← show cut (angular N' n) K = K from k,
      ev_cut,ev_cut,erase_low,erase_low,erase_low]
    rfl
  unfold Bare credit deposit
  rw [cut_add,f,cut_twice]

#print axioms carry_inherited
#print axioms credit_bare
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

