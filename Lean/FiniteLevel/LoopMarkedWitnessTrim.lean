import LoopMarkedWitness

/-!
# Evaluating the extra tag at one in the original outgoing weighted norm
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {J : Type} {U : TwoFields.Mixed l M J} {φ ψ₀ : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

variable (R₀ : J → Prop) (x : J → ℂ) (hx : disk x) (Y : Series J)

variable {d : ℕ} {A₁ : Fin n → TwoFields.Mixed l M J}
    {v : AngleSlot M → ℝ} (B : CoreForm E t v) (hv : ‖v‖ ≤ b)
    (e : AngleSlot M ↪ J) (he : ∀ i, x (e i) = v i) (clear : ∀ i, ¬ R₀ (e i))

variable (p : J → Point (fine l M) 1) (same₀ : ∀ i, p (e i) = TwoFields.corners l M i)
    (a₀ : ∀ i, incident p A₁ q hσ i ≤ quota s / 2)
open YMCS.RowSubstitution


def stripOne (J : Type) : J ⊕ Unit → Series J :=
  Sum.elim (fun i => MeanSeries.letter i 1) (fun _ => atom 0 1)

def stripped (Y₁ : Series (J ⊕ Unit)) := subst Y₁ (stripOne J)

lemma strip_row (i : J ⊕ Unit) :
    cost (w (TwoFields.whereAt p) hσ {TwoFields.whereAt (newPlace p o) i}) (stripOne J i) ≤ 1 := by
  cases i with
  | inl i =>
    change cost (w (TwoFields.whereAt p) hσ {TwoFields.whereAt p i}) (MeanSeries.letter i 1) ≤ 1
    simp [MeanSeries.letter,atomCost,w]
  | inr i => simp [stripOne,atomCost,w]

theorem strip_price (Y₁ : Series (J ⊕ Unit)) :
    cost (outgoing p hσ o) (stripped Y₁) ≤ cost (outgoing (newPlace p o) hσ o) Y₁ := by
  have r₀ := AbsoluteComposition.move (TwoFields.whereAt p) hσ
    (TwoFields.whereAt (newPlace p o)) hσ {scaledSite l o} id Y₁ (stripOne J)
    (fun _ _ => le_rfl) (strip_row hσ o p)
  rw [Set.image_id] at r₀
  unfold outgoing Marked.anchor
  rw [Jacobian.double_cost,Jacobian.double_cost]
  simpa [stripped] using r₀

include hx in
theorem strip_read (Y₁ : Series (J ⊕ Unit)) : ev x (stripped Y₁) = ev (extendOne x) Y₁ := by
  apply AbsoluteComposition.eval (fun _ => ()) (le_refl (0:ℝ)) Set.univ
    (fun _ => ()) Y₁ (stripOne J) (fun _ => Set.mem_univ _) ?_ (character x hx)
    (character _ (extend_one_disk x hx))
  · rintro (i|i)
    · change test _ (atom _ _) = _
      rw [basis_eval,Occurrence.point,Occurrence.point,mul_one]
      rfl
    change test _ (atom _ _) = _
    rw [basis_eval,(character x hx).zero,one_mul,Occurrence.point]
    rfl
  rintro (i|i) <;> simp [stripOne,MeanSeries.letter,atomCost,w]

#print axioms strip_row
#print axioms strip_price
#print axioms strip_read
end YMCS.Torus.WilsonLoop.Marked.Ball
