import RealPowerBounds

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

variable (g : ∀ n : ℕ, KernelRows.Rows (geo l M hr) (spectralArg Λ Z ^ n) (C₀*q^n))
  (valEq : Jacobian.read v Z = mat T) (sy : T.IsSymmetric) (qp : 0 ≤ q)

include g valEq sy qp in
theorem on_space (x : Space2 l M) :
    ‖HighForm.Series.step T Λ x‖ ≤ q*‖x‖ := by
  apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (mul_nonneg qp (norm_nonneg _))
  rw [← (sy.eigenvectorBasis rfl).repr.norm_map (HighForm.Series.step T Λ x),
    ← (sy.eigenvectorBasis rfl).repr.norm_map x,mul_pow,
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have k := on_mode hr T v g valEq qp
    ((sy.eigenvectorBasis rfl).orthonormal.ne_zero i) (sy.apply_eigenvectorBasis rfl i)
  rw [coords,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) k _) (sq_nonneg _)

include g valEq sy qp in
theorem bounds (k : 0 < Λ) :
    HighForm.Series.Bounds T (Λ*(1-q)) (Λ*(1+q)) := by
  intro x
  have p := (norm_inner_le_norm (𝕜 := ℝ) (HighForm.Series.step T Λ x) x).trans
    (mul_le_mul_of_nonneg_right (on_space hr T v g valEq sy qp x) (norm_nonneg _))
  rw [Real.norm_eq_abs,HighForm.Series.step,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.smul_apply,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    abs_le] at p
  have a := mul_le_mul_of_nonneg_left p.1 k.le
  have b := mul_le_mul_of_nonneg_left p.2 k.le
  rw [mul_sub,← mul_assoc Λ Λ⁻¹,mul_inv_cancel₀ k.ne',one_mul] at a b
  constructor <;> linarith

theorem positive_disk (s : Spectral B t m Λ C₀ q hr Z)
    (k : 0 < Λ) (p : 0 ≤ q) (hv : WilsonFree.RealPoint v) :
    0 < Λ*(1-q) ∧ HighForm.Series.Bounds (realOp Z v) (Λ*(1-q)) (Λ*(1+q)) := by
  have a : readsLeft B t m Λ Z := by
    obtain ⟨_,_,_,e⟩ := s.root
    filter_upwards [e] with u f hu
    obtain ⟨W,a,b,_⟩ := f hu
    exact ⟨W,a,b⟩
  have u := left_symmetry B a
  have f := real_op_symm v u
  have e := (real_mat v u hv).symm
  have b := bounds hr _ v s.series e f p k
  have g := mul_pos k (sub_pos.mpr s.upper)
  exact ⟨g,b⟩

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
