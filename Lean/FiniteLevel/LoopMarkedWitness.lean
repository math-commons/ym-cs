import LoopMarkedGateUniform

/-!
# One witness tag at the target anchor, free of extra weighted cost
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


def newPlace (p : J → Point (fine l M) 1) (o : Site (fine l M)) : J ⊕ Unit → Point (fine l M) 1 :=
  Sum.elim p (fun _ => locate o)

def taggedOnly (U : TwoFields.Mixed l M J) :=
  rename (enlarge l M J Unit) U

def witness (U : TwoFields.Mixed l M J) :=
  taggedOnly U * tagRow l M J ()

def selected (J : Type) : J ⊕ Unit → Prop :=
  Sum.elim (fun _ => False) (fun _ => True)

def extendOne (x : J → ℂ) : J ⊕ Unit → ℂ := Sum.elim x (fun _ => 1)

include hx in
lemma extend_one_disk : disk (extendOne x) := by
  rintro (i|i)
  · exact hx i
  exact norm_one.le

lemma new_budget (U : TwoFields.Mixed l M J) (a : Site (fine l M)) :
    cost (joint (newPlace p o) hσ a) (taggedOnly U) ≤
      cost (joint p hσ a) U :=
  rename_price _ _ _ _ (by rintro (i|i) <;> rfl) _ _

theorem witness_price (U : TwoFields.Mixed l M J) :
    cost (joint (newPlace p o) hσ o) (witness U) ≤ cost (joint p hσ o) U := by
  have a := RowSubstitution.attach (TwoFields.mark (newPlace p o)) (angleRate l hσ)
    (show locate o ∈ ({locate o} : Set (Point (fine l M) 1)) from rfl)
    (taggedOnly U) (tagRow l M J ())
  have y : cost (w (TwoFields.mark (newPlace p o)) (angleRate l hσ) {locate o})
      (tagRow l M J ()) = 1 := tag_price p hσ () (fun _ => locate o)
  rw [y,mul_one] at a
  exact a.trans (new_budget hσ o p U o)

theorem witness_incident (A₂ : Fin n → TwoFields.Mixed l M J) (i : Free l M) :
    incident (newPlace p o) (fun j => taggedOnly (A₂ j)) q hσ i ≤
      incident p A₂ q hσ i := by
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (new_budget hσ o p (A₂ j) (q j)) (Real.exp_pos _).le)

#print axioms extend_one_disk
#print axioms new_budget
#print axioms witness_price
#print axioms witness_incident
end YMCS.Torus.WilsonLoop.Marked.Ball
