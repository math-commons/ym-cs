import LoopMarkedLegHistory
import WhiteningSeries

/-!
# Recovering the matrix row witness from any accepted physical move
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
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open Conversion
open scoped RealInnerProductSpace
variable {γ η Λ₀ ξ ζ : ℝ} {hγ : 0 ≤ γ}
    {Z V : SeriesMat l M}
    (sp : Spectral E₀ t η Λ₀ ξ ζ hγ Z) (pc : PositiveChart Λ₀ ζ Z V)

theorem free_unit (l : ℕ+) (M : Shape) : ∃ Y : Space2 l M, ‖Y‖^2 = 1 := by
  have h : 0 < Fintype.card (Free l M) := by
    rw [free_count]
    positivity
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp h
  exact ⟨_,pulse_norm (ι:=Free l M) i⟩

include sp pc

theorem spectral_signs : 0 < Λ₀ ∧ 0 ≤ ζ := by
  obtain ⟨X,e⟩ := free_unit l M
  have n : X ≠ 0 := by intro h; simp [h] at e
  obtain ⟨Y,_,_,k⟩ := sp.root
  have u : Propagation.Box (0:AngleSlot M → ℝ) := by intro; simp
  obtain ⟨B,h,_,_⟩ := k.self_of_nhds u
  have p : 0 < Λ₀ := by
    have a := (h X).2
    rw [e,mul_one] at a
    exact (B.positive X n).trans_le a
  obtain ⟨O,_,_,g,_⟩ := pc.2.2 _ (WilsonFree.unit_real _ u)
  have a := (g X).1.trans (g X).2
  rw [e,mul_one,mul_one] at a
  have z := le_of_mul_le_mul_left a p
  exact ⟨p,by linarith⟩

theorem retained_chart :
    ∃ V₁, KernelRows.Rows (geo l M hγ) V₁ ((Real.sqrt Λ₀)⁻¹ * diskCost ξ ζ) ∧
      PositiveChart Λ₀ ζ Z V₁ := by
  obtain ⟨p,h⟩ := spectral_signs sp pc
  obtain ⟨U,_,k,_,w⟩ := on_real_disk _ _ sp p h
  exact ⟨U,k,w⟩

#print axioms free_unit
#print axioms spectral_signs
#print axioms retained_chart
end YMCS.Torus.WilsonLoop.Marked.Ball
