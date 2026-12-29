import TowerCost
import TowerLaw
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

set_option maxHeartbeats 800000 in
lemma Backed.upstairs (h : Backed p γ D d A C F M n J)
    (u : Anchor p J (anchoredLog p J)) (c : ComplexWindow p γ D σ T₀)
    (s₀ : Rect M N) (h₀ : ReadAt p γ D N F n J')
    (i₀ : Anchor p J' (anchoredLog p J')) (a₀ : Consistent p (topLog p s₀ J'))
    (g : SectionOn p M) (t : T₀ ≤ a*F) (i : F ≤ exp (σ*(a*F)/2))
    (s : SideFloor a F M) (f : 0 < F) (v : 5 ≤ x)
    (small : localCost M (σ*a) F ≤ exp (-(8*x)))
    (saved : exp (-(d/8*F)) ≤ exp (-(8*x)))
    (due : p.base + A*(Forest.count M/F^3) + C*(Forest.count M/F^3)*F ≤ x) :
    Estimates p γ D F n M x (topCap p s₀ J') := by
  have e : SideFloor 1 (a*F) M := by simpa [SideFloor] using s
  have z : exp (-(8*x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have m : Forest.count M*(2*exp (-(σ*(a*F)))) ≤ 1 := by
    rw [← mul_assoc σ a F]
    unfold localCost at small
    linarith
  have r := top_close c t i e h.1 u m s₀ h₀
  rw [← mul_assoc σ a F] at r
  have b : 0 ≤ localCost M (σ*a) F :=
    by have := Forest.count_pos M; unfold localCost; positivity
  have y := (r.integral g b (top_measurable a₀ g i₀)).1
  let W := scaledLaw J (topCap p s₀ J') y
  have loss : (W.sub (J.inner p.r₀)).mass ≤ exp (-(8*x))*J.mass := by
    have w := scaled_change (p := p) J _ y (r.estimate g b u.2.2.1)
    exact w.trans (mul_le_mul_of_nonneg_right small (le_trans (norm_nonneg _) J.le_mass))
  obtain ⟨I,o,eq,b₁⟩ := h.2.2.2
  have w : 0 < ‖I.trace‖ := by rw [eq]; exact source_pos l k _ f n
  have price : ‖I.trace‖ = (Z (inputGrid l n M) (F*l.val^n) k).re := by
    rw [eq]
    exact Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k (inputGrid l n M)
  exact expose h.1 u.2.2.1 o eq y
    (reliable_perturb I J W (a := p.r₀) w v
      (by rw [price]; exact b₁.trans (mul_le_mul_of_nonneg_left saved (by norm_num)))
      (by rw [price]; exact h.2.2.1.trans (Real.exp_le_exp.mpr due)) loss)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
