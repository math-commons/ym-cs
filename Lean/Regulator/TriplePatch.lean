import StationaryPair
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence Retained
namespace Combined
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {k j : ℤ} {c : ℂ} {C₁ T₀ L₀ : ℝ} {T₁ : Parameters}
  {N : YMCS.AnalyticHistory.Family (fine l M)}
  {G₁ G₂ G₀ : JointSource l M}

def leftLevel (k : ℤ) : LawIndex → ℤ
  | .empty => 0
  | _ => k

def rightLevel (k : ℤ) : LawIndex → ℤ
  | .paired => -k
  | _ => 0

lemma det_negative (k : ℤ) (U : Field M) :
    determinant (-k) U = conj (determinant k U) := by
  rcases lt_trichotomy k 0 with e|e|e
  · simp [determinant,e,e.not_gt]
  · simp [e,det_zero]
  · simp [determinant,e.not_gt,e]

lemma initial_product (k : ℤ) (U : Field M) (i : LawIndex) :
    component (Laws.start M β k) i U =
      (gauge β U : ℂ) * detPair (leftLevel k i) (rightLevel k i) U := by
  cases i
  · change density β k U = _
    simp [density,detPair,leftLevel,rightLevel,det_zero]
  · change (gauge β U:ℂ) = _
    simp [detPair,leftLevel,rightLevel,det_zero]
  · change (paired β k U:ℂ) = _
    simp only [detPair,leftLevel,rightLevel,det_negative,Complex.mul_conj,paired,
      Complex.normSq_eq_norm_sq,Complex.ofReal_mul]

theorem triple_patch (gate : Gate t) (k : ℤ) :
    ∃ d, 0 < d ∧ ∀ {M : Shape} {β : ℝ} {s : ℝ}, s ≤ d → ∀ i,
      PatchLive (component (Laws.start M β k) i) t s := by
  obtain ⟨w,g⟩ := start_disk k
  have p := gate.pos
  have b := w.pos
  refine ⟨min 1 (w.ρ/t),lt_min one_pos (by positivity),?_⟩
  intro N β s h i
  obtain ⟨c,F,_,inc⟩ := g N β i
  have f (u : AngleSlot N → ℝ) (a : ‖u‖ < s) :
      component (Laws.start N β k) i (expPoint t u) ≠ 0 ∧
      ContDiffAt ℝ ω (fun v => component (Laws.start N β k) i (expPoint t v)) u := by
    obtain ⟨e,r⟩ := lt_min_iff.mp (a.trans_le h)
    have q : ‖angleInput t u‖ < w.ρ := by
      apply (field_box b).mpr
      intro i j
      change |t * enter t u (i,j)| < _
      rw [abs_mul,abs_of_pos p,← Real.norm_eq_abs,mul_comm]
      exact (lt_div_iff₀ p).mp ((norm_le_pi_norm _ _).trans_lt ((gate.inside e.le).trans_lt r))
    have aa : FieldAt (Vacuum.lift (M := N)) (angleInput t u) := by
      exact at_lift contDiffAt_id
    have d₁ := density_analytic inc b _ q (Germ.cx (contDiffAt_const.mul aa.action))
    have y : Vacuum.lift (angleInput t u) = expPoint t u := gate.reads (unit_box e.le)
    refine ⟨by rw [← y]; exact d₁.1,?_⟩
    apply (d₁.2.comp u (chart_at (gate.regular e))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds e)] with v hv
    exact congrArg (component (Laws.start N β k) i) (gate.reads (unit_box hv.le)).symm
  exact ⟨fun u a => (f u a).2,fun u a => (f u a).1⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
