import LoopMarkedMatrixRead
/-!
# Concrete independent tags on arbitrary matrix chart series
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
open YMCS.Marked.Analytic ScoreRows.Propagation
variable {N : Shape}

def packed (C : Fin n → Chart N t b) (a c : Fin n → Color) (i : Fin n) : Series (Var N n) :=
  atom (degree N i) 1 * rename (includeLow _ _) ((C i).source (a i) (c i))

def values (C : Fin n → Chart N t b) (a c : Fin n → Color) (i : Fin n) :=
  (C i).entryValue (a i) (c i)

lemma ev_packed (C : Fin n → Chart N t b) (a c : Fin n → Color) (i : Fin n)
    {x : Var N n → ℂ} (hx : disk x) :
    ev x (packed C a c i) =
      x (.inr i) * ev (x ∘ Sum.inl) ((C i).source (a i) (c i)) := by
  rw [packed,ev_eq x hx,map_mul,read_atom,degree,Occurrence.point,mul_one]
  change _ * ev _ (rename _ _) = _
  rw [rename_ev]
  rfl

lemma represented (C : Fin n → Chart N t b) (a c : Fin n → Color) (hb₁ : b ≤ 1) :
    Represents t b (packed C a c) (values C a c) := by
  intro u hu α hα i
  have g := unit_box (hu.trans hb₁)
  have h : disk (Sum.elim (rc u) α) := by
    rintro (j|j)
    · exact rc_unit g j
    exact hα j
  rw [ev_packed _ _ _ _ h]
  exact congrArg (α i * ·) ((C i).entry_read (a i) (c i) u hu g)

lemma pack_all (C : Fin n → Chart N t b) (a c : Fin n → Color) :
    cut (unionAt (labels N) univ) (∑ i, packed C a c i) = 0 := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with x hx
  change ev (rc x) _ = ev (rc x) _
  have g := rc_unit hx
  have f := mask_disk (unionAt (labels (n:=n) N) univ) g
  rw [ev_cut,ev_eq _ f,map_sum,ev_eq _ g,map_zero]
  apply sum_eq_zero
  intro i _
  change ev _ _ = _
  rw [ev_packed _ _ _ _ f]
  simp [mask,unionAt,labels,tagSet]

#print axioms ev_packed
#print axioms represented
#print axioms pack_all
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
