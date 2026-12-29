import LoopMarkedFixedGauge

/-!
# The prescribed endpoint rotations hold on the full closed low chart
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


lemma fixed_at (P₀ : Potential l M) (t : ℝ) (x : Site (fine l M)) (v : Row M) :
    LinkAt (fun u => fixedGauge P₀ t u x) v := by
  let Z : Row M → Space (fine l M) :=
    fun u _ => Chart.level P₀ x ((t/2) • u)
  have y : ContDiffAt ℝ ω Z v := by
    unfold Z Chart.level MatrixData.pairing
    fun_prop
  exact at_lift y (x,0)

include mv f₀ in
theorem fixed_chart (v : Row M) (hv : ‖v‖ ≤ b) :
    expPoint t (realRead D₀ v) =
      rotate (fixedGauge P₀ t v) (E.center (expPoint t v)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,core,g₀,cover,margin,_⟩ := mv.data
  funext e
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  let X := fun u => (expPoint t (realRead D₀ u) e).val i j
  let Y := fun u => (rotate (fixedGauge P₀ t u) (E.center (expPoint t u)) e).val i j
  refine continue_real (u:=X) (v:=Y) cover.1 ?_ ?_ ?_ (hv.trans_lt margin)
  · intro u hu
    exact (exp_at t (realRead D₀ u) e i j).comp u (realRead_at D₀ (hu.trans cover.2.1))
  · intro u hu
    have U₁ := fixed_at P₀ t e.1 u
    have U₂ := (fixed_at P₀ t (Torus.step e.1 e.2) u).rev
    exact ((U₁.mul (actual_at g₀ cover core hu e)).mul U₂) i j
  filter_upwards [(exp_tends M t).eventually core.germ,explicit_germ f₀ g₀.pos] with u h₀ h₁
  simp only [X,Y,h₀,h₁]

include f₀ in
theorem stationary_real (v : Row M) (hv : ‖v‖ < 1) (j : AngleSlot (fine l M)) :
    evaluateReal (D₀ j) v = (realRead D₀ v j : ℂ) := by
  refine continue_real (u:=evaluateReal (D₀ j))
    (v:=fun x => (realRead D₀ x j : ℂ)) zero_lt_one (fun _ h => analytic_eval _ h)
    (fun _ h => Germ.cx (contDiffAt_pi.mp (realRead_at D₀ h) j)) ?_ hv
  filter_upwards [f₀] with u h
  simp [realRead,h]

#print axioms fixed_at
#print axioms fixed_chart
#print axioms stationary_real
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
