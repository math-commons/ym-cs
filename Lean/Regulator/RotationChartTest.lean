import RotationPoint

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

variable {a : ℝ} {k : Axis} {T : Series Index}
    (ha : 0 < a) (he : 0 < E) (hb : 0 < b)

variable (Γ : Gauge l M) (y : Variables l M) (i : Edge l M)
abbrev InputsAt (l : ℕ+) (M : Shape) :=
  Edge l M → Index → Series (Letter l M)
variable (Z : InputsAt l M)

def argumentAt (y : Variables l M) := (1/4:ℝ) • argument y.1 y.2

structure Linear (B : Branch l M β τ A) (Γ : Gauge l M) (Z : InputsAt l M)
    (L : Lift l M) (hr : 0 ≤ r) (E η δ : ℝ) : Prop where
  continuous : Tendsto Γ (𝓝 0) (𝓝 0)
  input : ∀ i j, cost (w (marks l M) (add_nonneg hr hr) {scaledSite l i.1}) (Z i j) ≤ E
  starts : ∀ i j, Starts 1 (Z i j)
  output : accepts hr (δ/2) L
  pure : ∀ j, degreePart 1 (L j) = L j
  reads : ∀ᶠ y in 𝓝 (0:Variables l M),
    (∀ i j, evaluateReal (Z i j) (argumentAt y) = (packet B η Γ y i j:ℂ)) ∧
    (∀ j, evaluateReal (L j) (argumentAt y) = (slope (packet B η Γ y j.1) j.2:ℂ))

variable (pΓ : Tendsto Γ (𝓝 0) (𝓝 0))
include pΓ
theorem angle_near (η b : ℝ) :
    Tendsto (rotatedAngle B η b Γ) (𝓝 0) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have m := Angular.get_near.comp (near.comp (small_packet B Γ j.1 pΓ η b))
  simpa [rotatedAngle] using (tendsto_pi_nhds.mp m j.2).const_mul b⁻¹

include hb in
theorem gauge_id (η : ℝ) :
    ∀ᶠ y in 𝓝 (0:Variables l M),
      ∃ g, lift (atField b (rotatedAngle B η b Γ y)) =
        rotate g (rawPoint (highField B η b y.1 y.2)) := by
  have m := eventually_all.mpr fun i => (small_packet B Γ i pΓ η b).eventually recover
  filter_upwards [m] with y k
  refine ⟨fun z => link (b • Γ y.1 z),?_⟩
  funext i
  have v : atField b (rotatedAngle B η b Γ y) i =
      Angular.get (product (b • packet B η Γ y i)) := by
    funext c
    change b * (b⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ hb.ne']
  change link _ = _
  rw [v,k i,identity]

end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
