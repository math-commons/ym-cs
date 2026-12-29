import StripCutMixForm
/-! The sesquilinear matrix form is exactly the reflected norm of the complex linear combination in the same eigenbasis. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {P : Mat H.J}

lemma cross_sum (H : Panel) (D : Finset ℕ) (z : ℕ → ℂ) (P : ℕ → Mat H.J) (m n : ℕ) :
    form D z (fun i j => cross H (P i) (P j) m n) = reflected H (mix D z P) m n := by
  unfold reflected mix
  rw [form,Finset.sum_comm,conjTranspose_sum,Matrix.mul_sum,trace_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_mul,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [cross,conjTranspose_smul,Complex.star_def,Matrix.mul_smul,Matrix.smul_mul,
    trace_smul,smul_eq_mul]
  ring

lemma transmit_sum (H : Panel) (D : Finset ℕ) (z : ℕ → ℂ) (P : ℕ → Mat H.J) :
    transmit H (mix D z P) = mix D z (fun i => transmit H (P i)) := by
  funext ij
  simp only [transmit,block,rotate,mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,Finset.sum_div,mul_div_assoc]

lemma reflected_real (H : Panel) (P : Mat H.J) (m n : ℕ) :
    reflected H P m n = ((reflected H P m n).re : ℂ) := by
  rw [expand_trace,Complex.ofReal_re]

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
