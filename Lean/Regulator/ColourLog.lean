import ColourBlock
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
variable {Z : SeriesMat l M} {C₀ q₀ : ℝ}
  (v₁ v₂ : Value (AngleSlot M →₀ ℕ))
  (a : 0 ≤ C₀) (q₁ : 0 ≤ q₀)
  (sp : Spectral B t m Λ C₀ q₀ hr Z)

include a q₁ sp in
theorem colour_sum (v : Value (AngleSlot M →₀ ℕ)) :
    HasSum (fun n : ℕ => TraceSeries.coeff n •
      colourTrace j₁ (Jacobian.read v (spectralArg Λ Z) ^ (n+1)))
      (colourTrace j₁ (Jacobian.read v (logMat Λ Z))) := by
  have h := (log_sum hr a q₁ sp.upper sp.series).1
  simp only [colourTrace,Finset.smul_sum]
  refine hasSum_sum fun i _ => ?_
  have k := read_sum (j₁,i) (j₁,i) v h
  simp only [read_scaled,read_power,Matrix.smul_apply] at k
  exact k

lemma power_turn (e : Z₂ * mat (rotation g₁) = mat (rotation g₁) * Z₁) (n : ℕ) :
    Z₂^n * mat (rotation g₁) = mat (rotation g₁) * Z₁^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,e,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

include a q₁ sp in
theorem colour_log_invariant
    (e : Jacobian.read v₂ Z * mat (rotation g₁) = mat (rotation g₁) * Jacobian.read v₁ Z) :
    colourTrace j₁ (Jacobian.read v₂ (logMat Λ Z)) =
      colourTrace j₁ (Jacobian.read v₁ (logMat Λ Z)) := by
  have f (v : Value (AngleSlot M →₀ ℕ)) :
      Jacobian.read v (spectralArg Λ Z) = 1 - Λ⁻¹ • Jacobian.read v Z := by
    let r : SeriesMat l M →ₐ[ℝ] Matrix (Slot l M) (Slot l M) ℂ := (evaluate v).mapMatrix
    change r (1 - Λ⁻¹ • Z) = 1 - Λ⁻¹ • r Z
    rw [map_sub,map_smul,show r 1 = 1 from r.map_one]
  have w : Jacobian.read v₂ (spectralArg Λ Z) * mat (rotation g₁) =
      mat (rotation g₁) * Jacobian.read v₁ (spectralArg Λ Z) := by
    rw [f,f,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,e]
  exact (colour_sum hr B j₁ a q₁ sp v₂).unique
    ((colour_sum hr B j₁ a q₁ sp v₁).congr_fun fun n =>
      congrArg (TraceSeries.coeff n • ·) (colour_invariant g₁ j₁ _ _ (power_turn _ _ _ w (n+1))))
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
