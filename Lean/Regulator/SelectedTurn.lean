import FaceMatrix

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


open Conversion

def Matches (L : Lift l M) (a U : ℝ) :=
  ∀ T : AnalyticHistory.Map (fine l M) M, T.dest = parent l M →
    T.rows = reference L → Powers.Single l a U T

namespace Inputs
def TurnFor (L : Lift l M) (B : Branch l M β τ A) (hr : 0 ≤ r) (η δ b : ℝ) :=
  ∃ N : Lift l M, accepts hr (δ/2) L ∧ (∀ i, degreePart 1 (L i) = L i) ∧
    accepts hr (1/2) N ∧ (∀ i, Starts 2 (N i)) ∧ Rotates B (L+N) η b


end Inputs
namespace Smoothing

variable {a : ℝ} {k : Axis} {T : Series Index}
    (ha : 0 < a) (he : 0 < E) (hb : 0 < b)

variable (Γ : Gauge l M) (Z : InputsAt l M)
    (f : Linear B Γ Z L hr E η δ)
    {V : Axis → Series Index} (n : ∀ k, ‖V k‖ ≤ 1)
    (g : ∀ k, YMCS.LocalTaylor.Realizes (component k) a (V k)) (z : Room a E b)

include f ha he hb n g z in
theorem select_turn : Inputs.TurnFor L B hr η δ b := by
  refine ⟨higher Z V a E b,f.output,f.pure,?_,?_,rotates hr B L ha he hb Γ Z f g z⟩
  · intro j
    exact cost_attach (add_nonneg hr hr) ha he hb (marks l M) _ (Z j.1) z (f.input j.1) (n j.2)
  exact fun j => order ha he hb (Z j.1) z (f.starts j.1)


def Prepares (E b : ℝ) :=
  ∀ (l : ℕ+) (M : Shape) (β τ : ℝ) (A : Field (fine l M) → ℝ) (B : Branch l M β τ A)
    (Γ : Gauge l M) (Z : InputsAt l M) (L : Lift l M) (η δ r : ℝ) (hr : 0 ≤ r),
    Linear B Γ Z L hr E η δ → Inputs.TurnFor L B hr η δ b

include he in
theorem prepare : ∀ᶠ b in 𝓝[>] (0:ℝ), Prepares E b := by
  obtain ⟨a,p,f⟩ := recipe
  choose T n t using f
  filter_upwards [small_enough p he] with b y
  intro l M β τ A B Γ Z L η δ r hr z
  exact select_turn hr B L p he y.1 Γ Z z n t y.2

end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
