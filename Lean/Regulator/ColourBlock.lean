import LineCovariance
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

open YMCS.SpectralRows
variable (g₁ : Frames M) (j₁ : Free l M)
  (Z₁ Z₂ : Matrix (Slot l M) (Slot l M) ℂ)

def colourTrace (j : Free l M) (Z : Matrix (Slot l M) (Slot l M) ℂ) :=
  ∑ c : Axis, Z (j,c) (j,c)

def rotation (g : Frames M) : Op l M := (Slice.change l M g).toLinearEquiv.toLinearMap

lemma colour_support (h : i.1 ≠ j.1) : mat (rotation (l := l) g₁) i j = 0 := by
  have z : pulse j.1 j.2 i.1 = 0 := by simp [pulse,h]
  change ((Slice.high l M g₁ i.1 (pulse j.1 j.2 i.1) i.2:ℝ):ℂ) = 0
  rw [z,map_zero]
  simp

lemma colour_cycle :
    colourTrace j₁ (mat (rotation g₁) * Z₁) = colourTrace j₁ (Z₁ * mat (rotation g₁)) := by
  simp only [colourTrace,Matrix.mul_apply,Fintype.sum_prod_type]
  have e (i k : Free l M) (c d : Axis) (s : i ≠ k) :
      mat (rotation g₁) (i,c) (k,d) = 0 := colour_support _ _ _ s
  conv_lhs =>
    enter [2, c]
    rw [sum_eq_single j₁ (by intro i _ n; simp [e _ _ _ _ n.symm]) (by simp)]
  conv_rhs =>
    enter [2, c]
    rw [sum_eq_single j₁ (by intro i _ n; simp [e _ _ _ _ n]) (by simp)]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem colour_invariant (e : Z₂ * mat (rotation g₁) = mat (rotation g₁) * Z₁) :
    colourTrace j₁ Z₂ = colourTrace j₁ Z₁ := by
  let A := (Slice.change l M g₁).symm.toLinearEquiv.toLinearMap
  have a : mat (rotation g₁) * mat A = 1 := by
    rw [← product,← mat_one]
    congr 1
    apply LinearMap.ext
    intro x
    exact (Slice.change l M g₁).apply_symm_apply x
  have b : mat A * mat (rotation g₁) = 1 := by
    rw [← product,← mat_one]
    congr 1
    apply LinearMap.ext
    intro x
    exact (Slice.change l M g₁).symm_apply_apply x
  have d := colour_cycle g₁ j₁ (Z₁ * mat A)
  rw [← Matrix.mul_assoc,← e,Matrix.mul_assoc,a,Matrix.mul_one,
    Matrix.mul_assoc,b,Matrix.mul_one] at d
  exact d
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
