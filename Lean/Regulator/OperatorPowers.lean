import MovingCost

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

lemma mat_one : mat (1 : Op l M) = 1 := by
  ext i j : 2
  have g := congrFun (insert_pulse j) (Sum.inl i)
  change pulse j.1 j.2 i.1 i.2 = _ at g
  change Complex.ofReal (pulse j.1 j.2 i.1 i.2) = _
  by_cases z : i = j <;> simp [g,z,Matrix.one_apply,pulse_diag]

lemma mat_power (n : ℕ) : mat (T ^ n) = mat T ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,mat_one]
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih]
    exact product _ _

lemma unit_power (n : ℕ) : unitMat (T ^ n) = unitMat T ^ n := by
  ext i j : 2
  rw [unitMat,unitMat,atPower,mat_power,embed,Matrix.map_apply,constEntry]

lemma mat_step (k : ℝ) :
    mat (HighForm.Series.step T k) = 1 - k⁻¹ • mat T := by
  rw [← mat_one]
  ext i j : 2
  simp only [mat,Matrix.of_apply,HighForm.Series.step,Matrix.sub_apply,Matrix.smul_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.real_smul]
  rfl

lemma unit_step (k : ℝ) :
    unitMat (HighForm.Series.step T k) = 1 - k⁻¹ • unitMat T := by
  let g : Matrix (Slot l M) (Slot l M) ℂ →ₐ[ℝ] SeriesMat l M :=
    (IsScalarTower.toAlgHom ℝ ℂ (OutputSeries M)).mapMatrix
  change g (mat (HighForm.Series.step T k)) = 1 - k⁻¹ • g (mat T)
  have e : g 1 = 1 := g.map_one
  rw [mat_step,map_sub,map_smul,e]

include h in
lemma slot_shell :
    (∑ j : Slot l M, Real.exp (-r * dist (loc i) (loc j))) ≤ 3*highShell l r := by
  rw [Fintype.sum_prod_type,sum_comm]
  exact (sum_le_sum fun _ _ => high_shell h i.1).trans_eq (by simp [Axis])

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
