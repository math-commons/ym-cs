import LoopMarkedWallPrice

/-!
# Reading the switched angular series and keeping it inside its local inverse chart
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Stable
open YMCS.Triple YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Germ
open scoped ContDiff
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

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {ρ : ℝ} (d₀ : Original s E t b ρ hσ L)
   (read : FieldSeries (rawRadius s ρ) 1 ψ F)

open YMCS.Descent YMCS.Descent.Chart YMCS.Descent.Stokes YMCS.Descent.First
open ScoreRows.Propagation.Assembly.Smoothing
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible.LocalLift

open Assembly.Smoothing.MatrixData
variable {P₀ : Potential l M} {D₀ : AnglesAt l M}
  (f₀ : Chart.Follows E₀ P₀ (t/2) D₀)

variable {a ξ : ℝ} {A₁ : Axis → Series Smoothing.Index}
  (w₀ : WallDisk a A₁)
  (P₁ : J → Point (fine l M) 1) (u₀ : 0 ≤ ξ)
  {S₁ S₂ : Smoothing.Index → Series J}


include w₀ hx in
lemma wall_eval
    (s₁ : ∀ i, cost (w P₁ hσ {locate o}) (S₁ i) ≤ a/2)
    (b₁ : Smoothing.Triple) (k : ∀ i, ev x (S₁ i) = (b₁ i : ℂ)) :
    ‖b₁‖ ≤ a ∧ ∀ j, ev x (subst (A₁ j) (normalize a S₁)) = wallEntry j b₁ := by
  have p₀ := w₀.pos
  have z (i) : |b₁ i| ≤ a := by
    have h := (contract (character x hx) (S₁ i)).trans ((boundNorm _ _).trans (s₁ i))
    change ‖ev x (S₁ i)‖ ≤ _ at h
    rw [k,Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans (half_le_self p₀.le)
  refine ⟨(pi_norm_le_iff_of_nonneg p₀.le).mpr (fun i => by simpa using z i),?_⟩
  let v₀ := a⁻¹ • b₁
  have v₁ : ∀ i, |v₀ i| ≤ 1 := by
    intro i
    rw [show v₀ i = a⁻¹*b₁ i from rfl,abs_mul,abs_of_pos (inv_pos.mpr p₀),inv_mul_le_iff₀ p₀,mul_one]
    exact z i
  intro j
  have g := w₀.reads j v₀ v₁
  have e (i) : evaluate (character x hx) (normalize a S₁ i) =
      (unitPoint v₀ v₁).atM (Finsupp.single i 1) := by
    rw [normalize,unitPoint,Occurrence.point]
    change ev x (a⁻¹ • S₁ i) = (↑(a⁻¹*b₁ i):ℂ)
    rw [ev_real,k,Complex.ofReal_mul]
  have h₀ := AbsoluteComposition.eval P₁ hσ {locate o} (fun _ => locate o)
    (A₁ j) (normalize a S₁) (fun _ => rfl)
    (fun i => (normalized_price hσ o P₁ p₀ _ s₁ i).trans (by norm_num))
    (character x hx) (unitPoint v₀ v₁) e
  unfold v₀ at g
  rw [smul_inv_smul₀ p₀.ne'] at g
  exact h₀.trans g

lemma wall_frozen (g y : Angular.R) :
    wall (Chart.triple g y (0:Angular.R)) = Angular.put y := by
  change ScoreRows.link g * Angular.put 0 * (ScoreRows.link g)⁻¹ * Angular.put y = _
  simp [Angular.put_zero]

lemma part1 (g y z : Angular.R) :
    part 1 (Chart.triple g y z) = y := rfl

#print axioms wall_eval
#print axioms wall_frozen
#print axioms part1
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
