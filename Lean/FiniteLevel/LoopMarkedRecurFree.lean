import LoopMarkedMatrixStation
/-!
# The physical logarithm preserves vanishing after all tags are set to zero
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
variable {N : Shape}

def tags (N : Shape) (n : ℕ) : Set (Var N n) := unionAt (labels N) univ

def Inherited (R : Series (Var N n)) : Prop :=
  cut (tags N n) R = 0 ∧ cut (angular N n) R = 0

include hb in
theorem whole_marks (forms : ∀ v, ‖v‖ ≤ b → Nonempty (CoreForm E t v))
    {R : Series (Var (fine l M) n)} {Z : Series (Var M n)}
    (free : cut (tags _ _) R = 0)
    (w : Whole (includeLow _ _) (tagged L (Fin n)) R s E t b ε δ G Z) :
    cut (tags _ _) Z = 0 := by
  have dis : ∀ i j, includeLow (AngleSlot M) (Fin n) j ∉ labels M i :=
    tag_disjoint (fun i => {i})
  have co : Coordinated (tagged L (Fin n)) (labels M) (labels (fine l M)) :=
    tagged_coordinated L _
  have e : mask (tags M n) (0 : Var M n → ℂ) = 0 := by funext j; simp [mask]
  apply exp_identifies _ _ (by rw [ev_cut,e,w.1]) (by simp [ev_eq _ (show disk (0 : Var M n → ℂ) from fun _ => by simp)])
  have h := actual_masks (includeLow _ _) (labels M) dis hb forms
  filter_upwards [h.germ] with x hx
  obtain ⟨r,hr⟩ := hx
  let p := hideAt (includeLow _ _) (labels M) dis univ r
  rw [← hr,ev_cut,ev_eq _ r.unit,map_zero,Complex.exp_zero]
  change Complex.exp (ev p.x Z) = 1
  rw [(w.2 p).2.2,div_eq_iff (w.2 p).1,one_mul]
  exact unmarked_mass (s:=s) (ε:=ε) (δ:=δ) (G:=G) (includeLow _ _) (tagged L (Fin n))
    R (labels M) (labels _) dis co univ free r

#print axioms whole_marks
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

