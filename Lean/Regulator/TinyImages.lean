import PhysicalContinuation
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
variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
    {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
    {Λ : ℝ}


open YMCS.Ward.Link (angular)
def Lifted (L : JointLift l M) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
    (v : AngleSlot (fine l M) → ℝ) :=
  ∀ i, evaluateReal (L i) (Sum.elim x u) = (v i:ℂ)

lemma vector_read {v} (e : Lifted L u x v) : realRead L (Sum.elim x u) = v :=
  funext fun i => by rw [realRead,e i,Complex.ofReal_re]

theorem tiny_images (rep : ReadsCenter B t Y)
    (c : PositiveChart Λ q Z V) (h : LiftGerm B t z V L) (D : Domain (fine l M)) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ),
      ∃ v, Related D (t/2) v (YMCS.Ward.Link.angular (t/2) (pushedField Y V t z u x)) ∧
        Lifted L u x v := by
  filter_upwards [Propagation.boxes,(enter_limit M t).eventually Propagation.boxes,
    center_agrees rep,h D] with u hu hw g d
  obtain ⟨O,k⟩ := read_operator c hw
  filter_upwards [Propagation.boxes,d hu hw O k] with x hx e
  obtain ⟨v,a,b⟩ := e hx
  refine ⟨v,?_,fun i => (eval_eq _ _ (both u x hu hx)).trans (b i)⟩
  rw [pushedField,g hw,high_agrees hw O k]
  exact a

theorem vanishing_lift (gate : Gate t) (rep : ReadsCenter B t Y)
    (c : PositiveChart Λ q Z V) (h : LiftGerm B t z V L) (i) :
    entry 0 (L i) = 0 := by
  have w : Propagation.Box (0 : Slot l M ⊕ AngleSlot M → ℝ) := unit_box (by simp)
  have eq : Sum.elim (0 : Slot l M → ℝ) (0 : AngleSlot M → ℝ) = 0 := by
    funext j
    cases j <;> rfl
  rw [← read_zero _ w,← eval_eq _ _ w,← eq]
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_lt_add
  intro ε p
  let D : Domain (fine l M) :=
    ⟨{U | ‖YMCS.Ward.Link.angular (t/2) U‖ < ε},
      by
        refine (angle_tends (M := fine l M) (half_pos gate.pos)).eventually
          (p := fun v => ‖v‖ < ε) ?_
        exact continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa))⟩
  obtain ⟨v,⟨_,_,g,W,_,e,rfl,_⟩,b⟩ :=
    (tiny_images rep c h D).self_of_nhds.self_of_nhds
  rw [zero_add,b i,Complex.norm_real]
  exact (norm_le_pi_norm _ i).trans_lt e

end
end YMCS.Torus.Vacuum.Slice.Continuation
