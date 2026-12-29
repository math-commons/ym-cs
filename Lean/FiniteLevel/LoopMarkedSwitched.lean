import LoopMarkedWindow

/-!
# Full joint angular rows and a small positive high part in the same local metric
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
variable (v₀ : StableWindow s hσ P₀ D₀ a t ρ ξ)


lemma strip_subsidy (D : Series (AngleSlot M)) (R : mixed l M)
    (x₀ : Site (fine l M)) :
    cost (site hσ x₀) (TwoFields.strip 0 (raised l D + R)) ≤
      cost (site hσ x₀) R := by
  apply (SpatialCost.converges _ _).tsum_le_tsum _ (SpatialCost.converges _ _)
  intro n
  apply mul_le_mul_of_nonneg_left _ (SpatialCost.pos _ _)
  rw [TwoFields.strip_coeff]
  split
  · rename_i h
    have m : AbsoluteSeries.entry n (raised l D + R) =
        AbsoluteSeries.entry n (raised l D) + AbsoluteSeries.entry n R :=
      map_add (projection _) _ _
    have e := congrArg (AbsoluteSeries.entry n) (raise_pure l D)
    rw [TwoFields.strip_coeff,if_pos h] at e
    rw [m,e,show AbsoluteSeries.entry n (0:mixed l M) = 0 from map_zero (projection n),zero_add]
  simp

include v₀ d₀

omit v₀ in
lemma StableWindow.charge (j : AngleSlot (fine l M)) :
    cost (site hσ j.1.1) ((scaleHigh s/ρ) • L j) ≤ scaleHigh s / ρ := by
  have y := div_pos (positive_high s) d₀.radius
  rw [scaleCost,abs_of_pos y]
  exact mul_le_of_le_one_right y.le (d₀.rows j)

lemma StableWindow.on (e₀ : Edge l M) (i : Smoothing.Index) :
    cost (site hσ e₀.1) (feedRows s P₀ D₀ t ρ L e₀ i) ≤ a/2 := by
  rw [feedRows,Chart.triple]
  split
  · exact (raise_cost hσ e₀.1 _).trans (v₀.gauge e₀.1 i.2)
  split
  · exact v₀.middle hσ (e₀,i.2)
  exact (StableWindow.charge hσ d₀ (e₀,i.2)).trans v₀.room

omit v₀ in
lemma StableWindow.change (e₀ : Edge l M) (i : Smoothing.Index) :
    cost (site hσ e₀.1) (feedRows s P₀ D₀ t ρ L e₀ i -
      feedRows s P₀ D₀ t ρ 0 e₀ i) ≤ scaleHigh s / ρ := by
  have y := div_pos (positive_high s) d₀.radius
  rw [feedRows,feedRows,Chart.triple,Chart.triple]
  split
  · rw [sub_self,zeroCost]
    exact y.le
  split
  · rw [sub_self,zeroCost]
    exact y.le
  rw [Pi.zero_apply,smul_zero,sub_zero]
  exact StableWindow.charge hσ d₀ (e₀,i.2)

include w₀ in
theorem StableWindow.allows :
    Allows (TwoFields.corners l M) hσ (locate ∘ AnalyticHistory.tail)
      (switchedRows s P₀ D₀ t ρ a L A₁) ξ := by
  intro j
  have q₁ := (correction_price (angleRate l hσ) j.1.1 w₀
    (TwoFields.mark (TwoFields.corners l M)) v₀.pos (v₀.on hσ d₀ j.1)
    (v₀.off hσ j.1) (StableWindow.change hσ d₀ j.1) j.2).trans v₀.high
  refine Or.inr ⟨(addCost _ _ _).trans ?_,(strip_subsidy hσ _ _ _).trans q₁⟩
  exact (add_le_add (v₀.center hσ j) (q₁.trans v₀.small)).trans (by norm_num)

#print axioms strip_subsidy
#print axioms StableWindow.charge
#print axioms StableWindow.on
#print axioms StableWindow.change
#print axioms StableWindow.allows
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
