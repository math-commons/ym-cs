import RotationChartTest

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

variable (Γ : Gauge l M) (Z : InputsAt l M)
    (f : Linear B Γ Z L hr E η δ)
    {V : Axis → Series Index} (n : ∀ k, ‖V k‖ ≤ 1)
    (g : ∀ k, YMCS.LocalTaylor.Realizes (component k) a (V k)) (z : Room a E b)

def higher (Z : InputsAt l M) (V : Axis → Series Index) (a E b : ℝ) : Lift l M :=
  fun j => attach (Z j.1) a E b (V j.2)

include f ha he hb g z in
theorem rotates :
    Inputs.Rotates B (L + higher Z V a E b) η b := by
  refine ⟨rotatedAngle B η b Γ,angle_near B Γ f.continuous η b,?_⟩
  filter_upwards [gauge_id B hb Γ f.continuous η,f.reads,
    (continuous_fst.tendsto _).eventually boxes,
    (continuous_snd.tendsto _).eventually boxes] with y v w hu hx
  refine ⟨?_,v⟩
  intro j
  have e : Box (argumentAt y) := argument_quarter y.1 y.2 hu hx
  have r := read_attach (add_nonneg hr hr) ha he hb (marks l M) _ (Z j.1) z (f.input j.1)
    e _ (w.1 j.1) (g j.2)
  change evaluateReal (L j + attach (Z j.1) a E b (V j.2)) (argumentAt y) = _
  rw [sum_read e,w.2 j,r,add_sub_cancel,rotatedAngle,Complex.ofReal_mul,Complex.real_smul]

include f ha he hb n g z in
theorem turn : Inputs.Turn B hr η δ b := by
  refine ⟨L,higher Z V a E b,f.output,f.pure,?_,?_,rotates hr B L ha he hb Γ Z f g z⟩
  · intro j
    exact cost_attach (add_nonneg hr hr) ha he hb (marks l M) _ (Z j.1) z (f.input j.1) (n j.2)
  exact fun j => order ha he hb (Z j.1) z (f.starts j.1)

def LinearAt (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (E η δ : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Inputs.Stage l τ n (fine l M) β C A → ∀ B : Branch l M β τ A,
    ∃ Γ Z L, Linear B Γ Z L hr E η δ

include he in
theorem common_turn :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ (l : ℕ+) (τ : ℝ) (r : ℝ) (hr : 0 ≤ r) (η δ : ℝ),
      LinearAt l τ hr E η δ → Inputs.Turns l τ hr η δ b := by
  obtain ⟨a,p,f⟩ := recipe
  choose T n t using f
  filter_upwards [small_enough p he] with b y
  intro l τ r hr η δ q n₀ M β C A s B
  obtain ⟨Γ,Z,L,f⟩ := q s B
  exact turn hr B L p he y.1 Γ Z f n t y.2

end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
