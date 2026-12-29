import TowerPaid
import DepthWeight

/-! The condition number of the lower complex measure. Retaining the
mass term in the proof of Backed.upstairs saves a factor exp x. -/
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
open YMCS.Depth

lemma sharpen_mass {I J W : Laws M} (v : 5 ≤ x) (w : 0 < ‖I.trace‖)
    (b : J.mass / ‖I.trace‖ ≤ exp x)
    (e : (W.sub (J.inner a)).mass ≤ exp (-(8*x))*J.mass)
    (z : ‖W.trace/I.trace - 1‖ ≤ 2*exp (-(4*x))) :
    W.mass ≤ 2*exp x * ‖W.trace‖ := by
  have u : exp (-(4*x)) ≤ 1/8 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ) < 8)]
    linarith only [add_one_le_exp (4*x),v]
  have q : exp (-(8*x)) ≤ 1/2 :=
    (exp_le_exp.mpr (by linarith only [v] : -(8*x) ≤ -(4*x))).trans
      (u.trans (by norm_num))
  have h := norm_sub_norm_le 1 (W.trace/I.trace)
  rw [norm_one,norm_div,norm_sub_rev] at h
  have t : 3/4 ≤ ‖W.trace‖/‖I.trace‖ := by linarith only [h,z,u]
  have c : 0 ≤ J.mass := (norm_nonneg _).trans J.le_mass
  have g := e.trans (mul_le_mul_of_nonneg_right q c)
  calc
    W.mass ≤ (W.sub (J.inner a)).mass + (J.inner a).mass := replace_mass _ _
    _ ≤ (1/2)*J.mass + J.mass := add_le_add g (J.inner_mass _)
    _ ≤ 2*exp x*‖W.trace‖ := by
      linarith only [(div_le_iff₀ w).mp b,
        mul_le_mul_of_nonneg_left ((le_div_iff₀ w).mp t) (exp_pos x).le]

lemma mass_of_scaled {W : Field M → ℂ} (y : Integrable W (prior M))
    (h : J.a 1 ≠ 0) (u : (scaledLaw J W y).trace ≠ 0)
    (v : (scaledLaw J W y).mass ≤ K * ‖(scaledLaw J W y).trace‖) :
    MassBound (prior M) W K := by
  rw [scaled_trace] at u v
  refine ⟨y,right_ne_zero_of_mul u,?_⟩
  simp only [Laws.mass,scaledLaw,norm_mul,integral_const_mul] at v
  rw [mul_left_comm] at v
  exact le_of_mul_le_mul_left v (norm_pos_iff.mpr h)

set_option maxHeartbeats 950000 in
lemma Backed.mass (h : Backed p γ D d A C F M n J)
    (u : Anchor p J (anchoredLog p J)) (c : ComplexWindow p γ D σ T₀)
    (s₀ : Rect M N) (h₀ : ReadAt p γ D N F n J')
    (g : SectionOn p M) (t : T₀ ≤ a*F) (i : F ≤ exp (σ*(a*F)/2))
    (s : SideFloor a F M) (f : 0 < F) (v : 5 ≤ x)
    (small : localCost M (σ*a) F ≤ exp (-(8*x)))
    (saved : exp (-(d/8*F)) ≤ exp (-(8*x)))
    (due : p.base + A*(Forest.count M/F^3) + C*(Forest.count M/F^3)*F ≤ x)
    (y : Integrable (topCap p s₀ J') (prior M)) :
    MassBound (prior M) (topCap p s₀ J') (2*exp x) := by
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
  let W := scaledLaw J (topCap p s₀ J') y
  have loss : (W.sub (J.inner p.r₀)).mass ≤ exp (-(8*x))*J.mass := by
    have w := scaled_change (p := p) J _ y (r.estimate g b u.2.2.1)
    exact w.trans (mul_le_mul_of_nonneg_right small (le_trans (norm_nonneg _) J.le_mass))
  obtain ⟨I,_,eq,b₁⟩ := h.2.2.2
  have w : 0 < ‖I.trace‖ := by rw [eq]; exact source_pos l k _ f n
  have price : ‖I.trace‖ = (Z (inputGrid l n M) (F*l.val^n) k).re := by
    rw [eq]
    exact Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k (inputGrid l n M)
  have paid : J.mass/‖I.trace‖ ≤ exp x := by
    rw [price]
    exact h.2.2.1.trans (Real.exp_le_exp.mpr due)
  have z₁ := reliable_perturb I J W (a := p.r₀) w v
    (by rw [price]; exact b₁.trans (mul_le_mul_of_nonneg_left saved (by norm_num))) paid loss
  exact mass_of_scaled y u.2.2.1 z₁.1 (sharpen_mass v w paid loss z₁.2.1)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
