import LogReadout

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

variable {p₀ q₀ : ℝ}

variable (T : Op l M) {m γ D₁ : ℝ} {n₀ : ℕ}
open YMCS.SpectralRows

variable {Z V : SeriesMat l M} (v : Value (AngleSlot M →₀ ℕ))

variable {Λ q ε C₀ : ℝ}

def readsLeft (t m Λ : ℝ) (Z : SeriesMat l M) :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Box u, ∃ W : Form (leftAction B (atField t u)),
    Controls m Λ W ∧ Jacobian.read (unitPoint u hu) Z = mat W.op

def readsRoot (t m Λ : ℝ) (Z V : SeriesMat l M) :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Box u, ∃ W : Form (leftAction B (atField t u)),
    Controls m Λ W ∧ Jacobian.read (unitPoint u hu) Z = mat W.op ∧
      Jacobian.read (unitPoint u hu) V = mat (HighForm.root W.symm)

def logMat (Λ : ℝ) (Z : SeriesMat l M) := TraceSeries.logs (spectralArg Λ Z)

def logIdentity (Λ : ℝ) (Z : SeriesMat l M) :=
  ∀ v : Value (AngleSlot M →₀ ℕ),
    Complex.exp (-evaluate v (logMat Λ Z).trace) = (Λ⁻¹ • Jacobian.read v Z).det

def diskCost (C q : ℝ) := C*(1-q)⁻¹

structure Spectral (t m Λ C₀ q : ℝ) (hr : 0 ≤ r) (Z : SeriesMat l M) : Prop where
  upper : q < 1
  series : ∀ n : ℕ, KernelRows.Rows (geo l M hr) (spectralArg Λ Z ^ n) (C₀*q^n)
  root : ∃ V, RootSum Λ Z V ∧
    KernelRows.Rows (geo l M hr) V ((Real.sqrt Λ)⁻¹ * diskCost C₀ q) ∧ readsRoot B t m Λ Z V
  log : KernelRows.Rows (geo l M hr) (logMat Λ Z) (diskCost C₀ q * q)
  det : logIdentity Λ Z

theorem spectral (p : 0 < m) (k : 0 < Λ)
    (z : readsLeft B t m Λ Z)
    (a : 0 ≤ C₀) (l₀ : 0 ≤ q) (u₁ : q < 1)
    (g : ∀ n : ℕ, KernelRows.Rows (geo l M hr) (spectralArg Λ Z ^ n) (C₀*q^n)) :
    Spectral B t m Λ C₀ q hr Z := by
  refine ⟨u₁,g,?_,(log_sum hr a l₀ u₁ g).2,?_⟩
  · obtain ⟨V,j,b⟩ := root_sum hr a l₀ u₁ g
    refine ⟨V,j,b,?_⟩
    filter_upwards [z] with u e
    intro hu
    obtain ⟨W,f,w⟩ := e hu
    exact ⟨W,f,w,read_root W.op _ j w W.symm f p k⟩
  intro v
  rw [logMat,moving_determinant hr v a l₀ u₁ g]
  let f : SeriesMat l M →ₐ[ℝ] Matrix (Slot l M) (Slot l M) ℂ := (evaluate v).mapMatrix
  have e : f 1 = 1 := f.map_one
  change (1 - f (1-Λ⁻¹ • Z)).det = _
  rw [map_sub,e,map_smul,sub_sub_cancel]
  rfl

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
