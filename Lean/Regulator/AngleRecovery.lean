import GaugeReading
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

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open YMCS.Ward Conversion
variable (p₀ : 0 < t)

include p₀
lemma chart_center (V : Field M) (e : Site M × Axis) :
    t • assemble M (Link.chart t V) e = Angular.get (V e) := by
  funext i
  change t * (Angular.get (V e) i / t) = _
  field_simp

theorem angle_near_field :
    ∀ᶠ V in 𝓝 (1:Field M), ∀ e : Site M × Axis,
       t • assemble M (Link.angular t V) e = Angular.angle (V e) := by
  refine eventually_all.mpr fun e => ?_
  have a : Tendsto (fun V : Field M => V e) (𝓝 1) (𝓝 1) := (continuous_apply _).tendsto _
  filter_upwards [a.eventually (Angular.get_near.eventually local_rad)] with V hv
  rw [Angular.angle,hv,← chart_center p₀ V e,size_at p₀]
  funext i
  change t * (Link.rad (Link.radius t (Link.chart t V) e) * Link.chart t V (e,i)) =
    Link.rad _ * (t * Link.chart t V (e,i))
  ring

theorem angle_tends : Tendsto (Link.angular (M := M) t) (𝓝 1) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have a : Tendsto (fun V : Field M => V i.1) (𝓝 1) (𝓝 1) := (continuous_apply _).tendsto _
  have b := (tendsto_pi_nhds.mp (Angular.angle_near.comp a) i.2).div_const t
  simp only [Pi.zero_apply,zero_div] at b
  refine b.congr' ?_
  filter_upwards [angle_near_field (M := M) p₀] with V h
  change Angular.angle (V i.1) i.2 / t = _
  rw [← h i.1]
  change t * Link.angular t V i / t = _
  field_simp

theorem enter_recovers :
    ∀ᶠ V in 𝓝 (1:Field M), lift (atField t (enter t (Link.angular (t/2) V))) = V := by
  have b : ∀ᶠ V in 𝓝 (1:Field M), ∀ e : Site M × Axis,
      Angular.test (Angular.angle (V e)) = Angular.get (V e) := by
    refine eventually_all.mpr fun e => ?_
    have a : Tendsto (fun V : Field M => V e) (𝓝 1) (𝓝 1) := (continuous_apply _).tendsto _
    exact a.eventually (Angular.get_near.eventually Angular.undo_right)
  filter_upwards [angle_near_field (M := M) (half_pos p₀),b,recover_near (M := M)] with V h y r
  have q : atField t (enter t (Link.angular (t/2) V)) = Vacuum.coord V := by
    funext e
    rw [enter_arg p₀,h e,y e]
    rfl
  rw [q,r]

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
