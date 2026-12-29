import PulseMatrix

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

abbrev SeriesMat (l : ℕ+) (M : Shape) :=
  Matrix (Slot l M) (Slot l M) (YMCS.AbsoluteSeries.A (AngleSlot M →₀ ℕ))

def center (t : ℝ) (u : AngleSlot M → ℝ) := (atField t u,selected B (atField t u))

def physical (t : ℝ) (u : AngleSlot M → ℝ) :=
  hessian (energy l M β τ A) (center B t u)

variable {N : Expansion l M} {X : Displacement l M}

def Represents (t : ℝ) (S : SeriesMat l M) :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Box u,
    let T := Jacobian.read (unitPoint u hu) S
    mat H.op * (1-T) = mat (physical B t u) ∧ Tᵀ * mat H.op = mat H.op * T

include s old in
theorem represents (a : 0 < η) (scale : -4*P.coefficient*η^2 = 1)
    (z : Matches H B P ρ η N X) : Represents B H ρ (scoreMatrix N X) := by
  have t : Tendsto (center B ρ) (𝓝 0) (𝓝 0) :=
    (small_field ρ).prodMk_nhds ((selected_limit B).comp (small_field ρ))
  filter_upwards [z,t.eventually ((regular_energy old).eventually (by simp))] with v e smooth
  intro hv
  have p : view B ρ η v (Propagation.displacement B ρ η v) = center B ρ v := by
    rw [view,true_field B v s a]
    rfl
  have d : ContDiffAt ℝ ω (energy l M β τ A)
      (view B ρ η v (Propagation.displacement B ρ η v)) := by rwa [p]
  have b : 1 - Jacobian.read (unitPoint v hv) (scoreMatrix N X) =
      mat ((inverse H).comp (physical B ρ v)) := by
    ext i j : 2
    have w := (e hv i j).unique (jacobian H B P _ _ s i j d)
    rw [scale,one_mul,raw,p] at w
    exact w
  have q : mat H.op * (1 - Jacobian.read (unitPoint v hv) (scoreMatrix N X)) =
      mat (physical B ρ v) := by
    rw [b,← product]
    congr 1
    apply LinearMap.ext
    intro x
    exact right H _
  exact ⟨q,metric H (Stationary.symmetric smooth) q⟩

omit s old in
theorem factor {S Q : SeriesMat l M} {q : ℝ} (v : Represents B H t S)
    (f : Jacobian.Factor (SpatialCost.actual loc (rawMark l M) h.le) S Q q) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Box u,
      let T := Jacobian.read (unitPoint u hu) Q
      Tᵀ * mat (physical B t u) * T = mat H.op := by
  filter_upwards [v] with u a
  intro hu
  obtain ⟨g,w⟩ := a hu
  rw [← g]
  exact f.2.2.2 _ _ w

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
