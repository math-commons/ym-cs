import StripCutBlock
/-! Finite autocorrelation equals the double spectral sum in the same basis for all choices of the two empty lengths. -/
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
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {P : Mat H.J}

def reflected (H : Panel) (P : Mat H.J) (m n : ℕ) :=
  (H.T^m * Pᴴ * H.T^n * P).trace

lemma expand_trace (H : Panel) (P : Mat H.J) (m n : ℕ) :
    reflected H P m n = ↑(∑ i, ∑ j,
      (basis H).e i ^ m * (basis H).e j ^ n * ‖rotate H P j i‖^2) := by
  let U := (basis H).U
  let D := YMCS.StripPrice.Cut.diag (fun i => (basis H).e i ^ m)
  have e : reflected H P m n = trace (D * ((P*U)ᴴ * H.T^n * (P*U))) := by
    unfold reflected
    conv_lhs => pattern H.T ^ m; rw [(basis H).pow m]
    rw [conjTranspose_mul,Matrix.mul_assoc U D,Matrix.mul_assoc U,Matrix.mul_assoc U,
      Matrix.mul_assoc U,trace_mul_comm]
    simp only [Matrix.mul_assoc,U,D]
  rw [e,trace,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  change (D * _) i i = _
  rw [show D = diagonal (fun j => (((basis H).e j ^ m : ℝ) : ℂ)) from rfl,diagonal_mul]
  have a : (P*U)ᴴ * H.T^n * (P*U) =
      (Uᴴ * (P*U))ᴴ * YMCS.StripPrice.Cut.diag (fun j => (basis H).e j ^ n) * (Uᴴ * (P*U)) := by
    rw [(basis H).pow n]
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,U]
  rw [a,Bridge.rayleigh_diagonal,← Complex.ofReal_mul,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [rotate,U,Matrix.mul_assoc]
  ring

lemma range_trace (H : Panel) (P : Mat H.J) (m n : ℕ) :
    (reflected H P m n).re = ∑' i : ℕ × ℕ,
      raw H i.1 ^ m * raw H i.2 ^ n * ‖block H P (i.2,i.1)‖^2 := by
  let d := Fintype.card H.J
  rw [expand_trace,Complex.ofReal_re,tsum_eq_sum (s := range d ×ˢ range d)]
  · rw [Finset.sum_product,← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp (listing H)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp (listing H)]
    refine sum_congr rfl fun j _ => ?_
    simp [raw,pad,block,d]
  rintro ⟨i,j⟩ h
  simp only [Finset.mem_product,mem_range,not_and] at h
  by_cases e : i < d
  · simp [block,show ¬j < Fintype.card H.J from h e]
  simp [block,show ¬i < Fintype.card H.J from e]

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
