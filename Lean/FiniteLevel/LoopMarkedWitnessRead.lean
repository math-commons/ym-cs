import LoopMarkedWitness

/-!
# The extra tag acts only on its distinguished target in the actual high-degree series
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


lemma only_eval (D : TwoFields.Mixed l M J) (y : Slot l M → ℝ) (v : J ⊕ Unit → ℂ) :
    ev (TwoFields.combined y v) (taggedOnly D) = ev (TwoFields.combined y (v ∘ Sum.inl)) D := by
  rw [taggedOnly,rename_ev]
  congr 1
  funext j
  cases j <;> rfl

lemma fresh (z : ℂ) : gate (selected J) z (extendOne x) ∘ Sum.inl = x := by
  funext j
  simp [selected,extendOne,gate]

include hx src

lemma only_value (D : TwoFields.Mixed l M J) (X : Modes l M)
    (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) (z : ℝ) (hz : |z| ≤ 1) :
    BoundMarks.value s ε X (gate (selected J) z (extendOne x)) (taggedOnly D) =
      BoundMarks.value s ε X x D := by
  let v := gate (selected J) z (extendOne x)
  have hv₁ := gate_disk (selected J) _ (extend_one_disk x hx) hz
  have g := high_unit src X hX
  rw [joint_live _ _ _ _ hv₁ g,joint_live _ _ _ _ hx g]
  change ev (TwoFields.combined _ v) (taggedOnly D) - ev (TwoFields.combined _ v) (taggedOnly D) =
    ev (TwoFields.combined _ x) D - ev (TwoFields.combined _ x) D
  rw [only_eval,only_eval]
  unfold v
  rw [fresh]

theorem witness_value (D : TwoFields.Mixed l M J) (X : Modes l M)
    (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) (z : ℝ) (hz : |z| ≤ 1) :
    BoundMarks.value s ε X (gate (selected J) z (extendOne x)) (witness D) =
      (z:ℂ) * BoundMarks.value s ε X x D := by
  let v := gate (selected J) z (extendOne x)
  have hv₁ := gate_disk (selected J) _ (extend_one_disk x hx) hz
  have g := high_unit src X hX
  rw [← only_value src x hx D X hX z hz,joint_live _ _ _ _ hv₁ g,
    joint_live _ _ _ _ hv₁ g,witness,map_mul,map_mul]
  have u (y : Slot l M → ℝ) (hy : ∀ i, |y i| ≤ 1) :
      evaluate (TwoFields.point y _ hy hv₁) (tagRow l M J ()) = (z:ℂ) := by
    change ev (TwoFields.combined y v) (tagRow l M J ()) = _
    rw [tag_ev]
    simp [v,gate,selected,extendOne]
  rw [u,u]
  ring

lemma inherited_value (A₂ : Fin n → TwoFields.Mixed l M J) (X : Modes l M)
    (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) (z : ℝ) (hz : |z| ≤ 1) :
    all_values s (fun j => taggedOnly (A₂ j)) ε (gate (selected J) z (extendOne x)) X =
      all_values s A₂ ε x X :=
  sum_congr rfl (fun i _ => only_value src x hx (A₂ i) X hX z hz)

#print axioms only_eval
#print axioms fresh
#print axioms only_value
#print axioms witness_value
#print axioms inherited_value
end YMCS.Torus.WilsonLoop.Marked.Ball
