import LoopMarkedInflate

/-!
# Exact radial tests for the physical unrotated displacement at any low background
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

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {ρ : ℝ} (d₀ : Original s E t b ρ hσ L)
   (read : FieldSeries (rawRadius s ρ) 1 ψ F)


include src d₀ read hx hv he p same₀

lemma Original.value (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    ev (rowAt (inflate e L) (highArgument (scaleHigh s) ε X) x) F = ψ (shock B ε X) := by
  have z := d₀.enlarged hσ e p same₀
  have b := disk_row _ _ _ _ z _ x (high_unit src X hX) hx
  rw [d₀.shock_at src hσ x B hv e he X hX] at b ⊢
  have u : ∀ i, |kickPoint B s ρ ε X i| ≤ 1 := by
    intro i
    simpa [rc] using b i
  have v₁ : ‖kickPoint B s ρ ε X‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simpa using u i)
  rw [← kick_exp B s X d₀.radius,← read _ v₁ u]
  rfl

theorem Original.observe (base : ψ 1 = 0)
    (bounded : ∀ Y, ‖ψ Y‖ ≤ 2) (cont : Continuous ψ)
    (limit : ∀ X : Modes l M, Tendsto (fun z : ℝ =>
      ψ (shock B ε (z • X)) / (z:ℂ)^d) (𝓝[≠] 0) (𝓝 (ψ₀ X))) :
    Observed s ε δ x (subst F (inflate e L)) (fun X => ψ (shock B ε X)) ψ₀ d := by
  obtain ⟨a,c,_⟩ := physical_disc src
  have z : (0 : Modes l M) ∈ Gibbs.box (Free l M) (δ/ε) := by
    rw [box_balls]
    intro i
    simpa using (div_pos c a).le
  have y := d₀.value src hσ x hx B hv e he p same₀ read
  have v₀ := y 0 z
  have u : highArgument (scaleHigh s) ε (0:Modes l M) = 0 := by ext; simp [highArgument]
  rw [u,shock_zero,base] at v₀
  refine ⟨fun X => bounded _,cont.comp (shock_cont B),limit,?_⟩
  intro X hX
  rw [increment_actual _ _ _ _ _ src (d₀.enlarged hσ e p same₀) X hX x hx,
    increment,y X hX,v₀,sub_zero]

#print axioms Original.value
#print axioms Original.observe
end YMCS.Torus.WilsonLoop.Marked.Ball
