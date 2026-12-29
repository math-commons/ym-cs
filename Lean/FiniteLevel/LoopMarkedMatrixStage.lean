import LoopMarkedStationaryRead
/-!
# Composition of chart matrices in the same physical stationary field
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
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion

structure Stage (N N' : Shape) (t b : ℝ)
    (S : AngleSlot N' → Series (AngleSlot N)) where
  field : Field N → Field N'
  one : field 1 = 1
  row : ∀ j, ‖S j‖ ≤ 1
  room : b ≤ 1
  read : ∀ u : AngleSlot N → ℝ, ‖u‖ ≤ b →
    ∃ y : AngleSlot N' → ℝ, ‖y‖ ≤ b ∧
      expPoint t y = field (expPoint t u) ∧ ∀ i, ev (rc u) (S i) = rc y i
  spin : ∀ g : SU, ((∃ a, g = halfturn a) ∨ g = wheel) →
    ∀ u : AngleSlot N → ℝ, ‖u‖ ≤ b →
      field (rotate (fun _ => g) (expPoint t u)) =
        rotate (fun _ => g) (field (expPoint t u))

namespace Stage
variable {N N' : Shape} {S : AngleSlot N' → Series (AngleSlot N)}
    (w : Stage N N' t b S) (C : Chart N' t b)

def pull (w : Stage N N' t b S) (C : Chart N' t b) : Chart N t b where
  value := C.value ∘ w.field
  one := by rw [Function.comp_apply,w.one,C.one]
  series := C.series.map (fun A => subst A S)
  read := by
    intro u hu h
    obtain ⟨y,r,f,g⟩ := w.read u hu
    rw [Function.comp_apply,← f,← C.read y r (unit_box (r.trans w.room))]
    ext i j
    exact read_substitution w.row (rc_unit h) (rc_unit (unit_box (r.trans w.room))) g (C.series i j)

theorem rotates (a : C.Rotates) : (w.pull C).Rotates := by
  intro g k u hu
  obtain ⟨y,r,f,_⟩ := w.read u hu
  simp only [pull,Function.comp_apply,w.spin g k u hu,← f,a g k y r]

lemma source (hb₀ : 0 < b) (i j : Color) :
    (w.pull C).source i j = subst (C.source i j) S := by
  apply YMCS.Degrees.germ_ext
  have h₁ : ∀ᶠ u : AngleSlot N → ℝ in 𝓝 0, ‖u‖ ≤ b := by
    filter_upwards [Metric.closedBall_mem_nhds 0 hb₀] with u h
    simpa using h
  filter_upwards [h₁] with u hu h
  obtain ⟨y,r,f,g⟩ := w.read u hu
  have c := unit_box (r.trans w.room)
  refine ((w.pull C).entry_read i j u hu h).trans ?_
  refine Eq.trans ?_ (read_substitution w.row (rc_unit h) (rc_unit c) g (C.source i j)).symm
  rw [show (w.pull C).entryValue i j (expPoint t u) = C.entryValue i j (expPoint t y) by
    rw [f]; rfl]
  exact (C.entry_read i j y r c).symm

#print axioms pull
#print axioms rotates
#print axioms source
end Stage
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
