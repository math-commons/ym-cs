import LoopMarkedExitRare
/-!
# A single absolute failure on the actual ledger with the calibration cost exposed
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Door
open YMCS.Torus.Vacuum Slice Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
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
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

open Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

open Combined.Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {H₀ t₃ T₃ : ℝ}
open Forest.Fold (weights amplitude surcharge)

variable {p₀ : Comparison.Budget} {D₃ B₀ F₀ : ℝ}

variable {C₀ c₀ t₀ P₀ γ r₀ ρ₀ : ℝ}
variable (plan : Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')


variable {J₂ : Laws (z₀ n).grid}
  (path : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts
    (z₀ 0).grid (z₀ 0).coupling k i v I₁ J₁ T')
  (p₃ : 0 ≤ C₃)
  (a₀ : Admissible p₀ (Forest.Fold.responseCost C₃ r (t/2) μ) H₀ t₃ T₃ B₀)
  (prices : book.Balanced s₂ t L₀ T₀ n) (hc : 0 < c) (cb : c < b)
  {limit₀ q₀ : ℝ} {price : ℕ → ℝ}
  (nz : 0 < ‖(original z₀ k).trace‖)
  (cal : ∀ j ≤ n, Real.log (Combined.Axial.mass book k j / ‖(original z₀ k).trace‖) ≤ price j)
  (fee : ∀ j < n, price j + p₀.cap (z₀ j).coupling ≤ limit₀ - q₀*(z₀ j).coupling)

include path prices hc cb nz cal fee in
theorem cash (hi : i < n) (h : 0 < v.coupling) (f : Comparison.Test v.grid)
    (test : Checks (original z₀ k) I₁ J₁ f
      (p₀.K + p₀.L*p₀.v*v.coupling) (p₀.d*v.coupling)) :
    Slot.PairSum.unsigned f (Slot.PairSum.clip t c i J₁.a) ≤
      Real.exp limit₀ * ‖(original z₀ k).trace‖ * Real.exp (-(q₀*v.coupling)) := by
  have x := test.pay (Laws.initial _ _ _) (Laws.actual_positive _ _ _)
    path.run.forget.realized.1.run h
  rw [read_mass prices hi.le hc.le cb path.run] at x
  have g := (Slot.PairSum.variation_price (i:=i) (t:=t) (b:=c) f J₁).trans x
  have a := two_ratios (mass_pos ..) nz (cal i hi.le)
    ((div_le_iff₀ (mass_pos ..)).mpr (g.trans_eq (mul_comm _ _)))
  have y := fee i hi
  rw [← fixes_tag path.run.tested] at y
  have z := (div_le_iff₀ nz).mp (a.trans (Real.exp_le_exp.mpr y))
  rw [sub_eq_add_neg,Real.exp_add] at z
  exact z.trans_eq (by ring)

#print axioms cash

end
end YMCS.Torus.WilsonLoop.Marked.Ball.Door

