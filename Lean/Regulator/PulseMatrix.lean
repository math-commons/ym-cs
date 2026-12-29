import ScaleIdentity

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

abbrev Op (l : ℕ+) (M : Shape) := Space2 l M →ₗ[ℝ] Space2 l M

def mat (T : Op l M) : Matrix (Slot l M) (Slot l M) ℂ :=
  Matrix.of fun i j => ↑(T (pulse j.1 j.2) i.1 i.2)

lemma apply_op (T : Op l M) (v : Space2 l M) :
    T v i.1 i.2 = ∑ j : Slot l M, T (pulse j.1 j.2) i.1 i.2 * v j.1 j.2 := by
  let p := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℝ) i.2).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Free l M => Colour.Triple) i.1)
  have g : (∑ c, ∑ j, v j c • pulse j c : Space2 l M) = v :=
    superpose (fun j => v j.1 j.2)
  change p (T v) = _
  conv_lhs => rw [← g]
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

lemma product (T S : Op l M) : mat (T.comp S) = mat T * mat S := by
  ext i j : 2
  simp only [mat,Matrix.of_apply,LinearMap.comp_apply,Matrix.mul_apply]
  rw [apply_op i T (S _),Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]

lemma transpose {T : Op l M} (a : T.IsSymmetric) : (mat T)ᵀ = mat T := by
  ext i j : 2
  simp only [Matrix.transpose_apply,mat,Matrix.of_apply]
  rw [← test_axis,← test_axis,a,real_inner_comm]

lemma right (v : Space2 l M) : W.op (inverse W v) = v := by
  have e := LinearMap.surjective_of_injective (f := W.op)
    (Function.LeftInverse.injective (show Function.LeftInverse (inverse W) W.op from left W))
  obtain ⟨x,rfl⟩ := e v
  rw [left]

lemma metric {X : Matrix (Slot l M) (Slot l M) ℂ} {T : Op l M} (a : T.IsSymmetric)
    (w : mat W.op * (1-X) = mat T) : Xᵀ * mat W.op = mat W.op * X := by
  have e := congrArg Matrix.transpose w
  rw [transpose_mul,transpose W.symm,transpose a,← w,transpose_sub,transpose_one,sub_mul,
    one_mul,mul_sub,mul_one] at e
  exact sub_right_injective e

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
