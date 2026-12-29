import MatrixGerm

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

def realOp (Z : SeriesMat l M) (v : Value (AngleSlot M →₀ ℕ)) : Op l M where
  toFun x := vector fun i => ∑ j : Slot l M, (Jacobian.read v Z i j).re * x j.1 j.2
  map_add' x y := by
    ext i k
    change (∑ j : Slot l M, (Jacobian.read v Z (i,k) j).re * (x+y) j.1 j.2) = _ + _
    simp only [PiLp.add_apply,mul_add,sum_add_distrib]
    rfl
  map_smul' d x := by
    ext i k
    change (∑ j : Slot l M, (Jacobian.read v Z (i,k) j).re * (d • x) j.1 j.2) =
      d*(∑ j : Slot l M, (Jacobian.read v Z (i,k) j).re * x j.1 j.2)
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,mul_left_comm]

lemma real_coeff :
    (realOp Z v (pulse j.1 j.2)) i.1 i.2 = (Jacobian.read v Z i j).re := by
  change (∑ k : Slot l M, (Jacobian.read v Z i k).re * pulse j.1 j.2 k.1 k.2) = _
  rw [sum_eq_single j]
  · rw [pulse_diag,mul_one]
  · intro k _ n
    have w := congrFun (insert_pulse j) (Sum.inl k)
    change pulse j.1 j.2 k.1 k.2 = _ at w
    simp [w,n]
  simp

lemma real_mat (a : RealSymmetric Z) (p : WilsonFree.RealPoint v) :
    mat (realOp Z v) = Jacobian.read v Z := by
  ext i j : 2
  rw [mat,Matrix.of_apply,real_coeff]
  exact Complex.conj_eq_iff_re.mp (real_entries v a p i j)

lemma real_op_symm (a : RealSymmetric Z) : (realOp Z v).IsSymmetric := by
  intro x y
  rw [real_inner_comm (y := x),pairing_sum,pairing_sum]
  simp_rw [apply_op _ (realOp Z v) x,apply_op _ (realOp Z v) y,real_coeff,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have h : Jacobian.read v Z i j = Jacobian.read v Z j i :=
    congrArg (fun X => Jacobian.read v X j i) a.1
  rw [h]
  ring

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
