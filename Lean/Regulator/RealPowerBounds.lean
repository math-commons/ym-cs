import RealMatrix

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

lemma power_limit {d w a : ℝ} (p : 0 ≤ q) (s : 0 < w)
    (k : ∀ n : ℕ, d^n * w ≤ a*q^n) : d ≤ q := by
  by_contra! u
  have z := lt_of_le_of_lt p u
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p z.le)
    ((div_lt_one z).mpr u)).const_mul a
  rw [mul_zero] at t
  obtain ⟨n,h⟩ := (t.eventually (gt_mem_nhds s)).exists
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos z n),mul_comm w] at h
  exact h.not_ge (k n)

variable (g : ∀ n : ℕ, KernelRows.Rows (geo l M hr) (spectralArg Λ Z ^ n) (C₀*q^n))
  (valEq : Jacobian.read v Z = mat T)

include g valEq in
theorem on_vector (x : Space2 l M) (n : ℕ) :
    |(HighForm.Series.step T Λ ^ n) x i.1 i.2| ≤ C₀*q^n*‖x‖ := by
  have b : ∀ j : Slot l M,
      |(HighForm.Series.step T Λ ^ n) (pulse j.1 j.2) i.1 i.2| ≤
        cost ((geo l M hr).edge i j) ((spectralArg Λ Z ^ n) i j) := by
    intro j
    have f := (Evaluation.contract v ((spectralArg Λ Z ^ n) i j)).trans
      (boundNorm ((geo l M hr).edge i j) _)
    change ‖Jacobian.read v (spectralArg Λ Z ^ n) i j‖ ≤ _ at f
    rwa [read_power,read_argument T v valEq,← mat_power,mat,Matrix.of_apply,Complex.norm_real,
      Real.norm_eq_abs] at f
  rw [apply_op i]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (g n i) (norm_nonneg _)))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  have w : |x j.1 j.2| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (PiLp.norm_apply_le _ _)
  exact mul_le_mul (b j) w (abs_nonneg _) (SpatialCost.nonneg _ _)

include g valEq in
theorem on_mode (p : 0 ≤ q) {x : Space2 l M} (nz : x ≠ 0) {a : ℝ}
    (w : T x = a • x) : |HighForm.Series.rate a Λ| ≤ q := by
  obtain ⟨j,b⟩ : ∃ j : Slot l M, x j.1 j.2 ≠ 0 := by
    by_contra! f
    exact nz (by ext i c; exact f (i,c))
  apply power_limit (a := C₀*‖x‖) p (abs_pos.mpr b)
  intro n
  have k := on_vector hr j T v g valEq x n
  rw [mode w,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_pow] at k
  exact k.trans_eq (by ring)

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
