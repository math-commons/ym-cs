import PhysicalPowers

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

variable (v : Value (AngleSlot M →₀ ℕ))

def scalarEntry (i j : Slot l M) : SeriesMat l M →+ OutputSeries M where
  toFun X := X i j
  map_zero' := rfl
  map_add' _ _ := rfl

lemma read_sum {X : ℕ → SeriesMat l M} {Z : SeriesMat l M}
    (a : HasSum X Z) :
    HasSum (fun n => Jacobian.read v (X n) i j) (Jacobian.read v Z i j) := by
  have f : Continuous (scalarEntry i j) := (continuous_apply j).comp (continuous_apply i)
  exact (Evaluation.test v).hasSum (a.map (scalarEntry i j) f)

def spectralArg (K : ℝ) (Z : SeriesMat l M) := 1 - K⁻¹ • Z

lemma read_argument {Z : SeriesMat l M} (e : Jacobian.read v Z = mat T) :
    Jacobian.read v (spectralArg K Z) = mat (HighForm.Series.step T K) := by
  let f : SeriesMat l M →ₐ[ℝ] Matrix (Slot l M) (Slot l M) ℂ := (evaluate v).mapMatrix
  have a : f 1 = 1 := f.map_one
  change f (1 - K⁻¹ • Z) = _
  rw [mat_step,map_sub,map_smul,a,show f Z = _ from e]

lemma read_power (Z : SeriesMat l M) (n : ℕ) :
    Jacobian.read v (Z^n) = Jacobian.read v Z ^ n :=
  (evaluate v).mapMatrix.map_pow Z n

lemma read_scaled (Z : SeriesMat l M) (d : ℝ) :
    Jacobian.read v (d • Z) = d • Jacobian.read v Z := by
  ext i j : 2
  simp only [Jacobian.read,Matrix.map_apply,Matrix.smul_apply,map_smul]

lemma mat_scaled (d : ℝ) : mat (d • T) = d • mat T := by
  ext i j : 2
  simp [mat,Complex.real_smul]

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
