import AxialScale


open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)


namespace Smoothing

namespace MatrixData

open YMCS.AnalyticHistory.Powers
namespace Axial

open Schur.Window
variable (x y : Site M) (i j k : Axis) (a t : ℝ)

lemma at_spike (u : Angle M) :
    Schur.links (u + spike x i t) - Schur.links u = 2*t*(u x i).re + t^2 := by
  unfold Schur.links
  rw [← sum_sub_distrib,sum_eq_single i]
  · rw [← sum_sub_distrib,sum_eq_single x]
    · simp [spike,Complex.normSq_apply]
      ring
    · intro v _ e
      simp [spike,e]
    simp
  · intro k _ e
    simp [spike,e]
  simp

lemma cancel_linear {v w : ℝ} (f : ∀ t : ℝ, 2*t*v ≤ 2*t*w+t^2) : v = w := by
  have e := f (v-w)
  nlinarith [sq_nonneg (v-w)]

lemma response_identity {u : Angle (fine l M)} (g : Schur.History (fine l M) β C)
    (ht : 0 < τ)
    (e : Schur.block β τ C (spike y j a) u =
      Schur.value (β/l.val) (Schur.step l M τ C) (spike y j a)) :
    ((grid l M).full u x i).re =
      (spike y j a x i).re - τ * (a * (Schur.Window.kernel (Schur.step l M τ C) (y-x) i j).re) := by
  obtain ⟨hb,hc,_⟩ := Schur.history g
  obtain ⟨h₁,h₂,_⟩ := Schur.history (.advance g ht)
  let v := spike y j a
  have d : τ * (a * (Schur.Window.kernel (Schur.step l M τ C) (y-x) i j).re) =
      (v x i - (grid l M).full u x i).re := by
    apply cancel_linear
    intro t
    have p : Schur.value (β/l.val) (Schur.step l M τ C) (spike x i t+v) ≤
        Schur.block β τ C (spike x i t+v) u := by
      rw [Schur.physical hb ht]
      exact Schur.bound ht hc β _ _
    have b : 0 ≤ Schur.value (β/l.val) (Schur.step l M τ C) (spike x i t) := Schur.cost_nonneg h₂ _
    have f := single_value h₂ h₁ x y i j t a
    rw [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.re_ofReal_mul] at f
    have z := at_spike x i t (v-(grid l M).full u)
    rw [show v-(grid l M).full u+spike x i t = spike x i t+v-(grid l M).full u by abel] at z
    simp only [Pi.sub_apply] at z
    apply le_of_mul_le_mul_left _ (div_pos h₁ ht)
    rw [mul_add (β/l.val/τ),← mul_assoc (β/l.val/τ) (2*t)]
    have eq : β/l.val/τ * (2*t) * (τ * (a * (Schur.Window.kernel (Schur.step l M τ C) (y-x) i j).re)) =
        2*(β/l.val)*(a*t*(Schur.Window.kernel (Schur.step l M τ C) (y-x) i j).re) := by field_simp
    rw [eq]
    unfold Schur.block at e p
    unfold v at p z ⊢
    linarith only [f,e,p,b,congrArg (fun z => β/l.val/τ * z) z]
  rw [d,Complex.sub_re]
  unfold v
  ring

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
