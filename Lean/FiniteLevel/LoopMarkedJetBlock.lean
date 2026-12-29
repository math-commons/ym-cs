import LoopMarkedJetActual
/-!
# Exact tagged Taylor block after removal of all coarse-angle variables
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
variable (N : Shape)
    (c : Fin n → ℂ) (q : Fin n → Fin n → ℂ) (i : Fin n)

def degree (i : Fin n) : Var N n →₀ ℕ := Finsupp.single (.inr i) 1
def double (i j : Fin n) := degree N i + degree N j
def angular (n : ℕ) : Set (Var N n) := Set.range Sum.inl
def block := atom (degree N i) (c i) + atom (double N i i) (q i i / 2) +
  ∑ j ∈ univ.erase i, atom (double N i j) (q i j)

lemma read_atom {x : J → ℂ} (hx : disk x) (m : J →₀ ℕ) (c : ℂ) :
    evaluate (character x hx) (atom m c) = (character x hx).atM m * c :=
  basis_eval _ _ _

lemma block_read {x : Var N n → ℂ} (hx : disk x) :
    ev x (block N c q i) = jet c q i (x ∘ Sum.inr) := by
  rw [ev_eq _ hx,block,map_add,map_add,map_sum]
  simp only [read_atom,double,degree,Value.prod,Occurrence.point,jet,Function.comp_apply]
  ring

lemma erase_low (x : Var N n → ℂ) :
    mask (angular N n) x = point N (x ∘ Sum.inr) := by
  funext j
  cases j <;> simp [mask,angular,point]

theorem from_disk (Y : Series (Var N n))
    (h : ∀ α : Fin n → ℂ, disk α → ev (point N α) Y = jet c q i α) :
    cut (angular N n) Y = block N c q i := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with z hz
  have g : disk (rc z) := by intro j; simpa [rc] using hz j
  change ev (rc z) _ = ev (rc z) _
  rw [ev_cut,erase_low,h (rc z ∘ Sum.inr) (fun j => g (.inr j)),block_read _ _ _ _ g]

#print axioms read_atom
#print axioms block_read
#print axioms erase_low
#print axioms from_disk
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
