import StripCutActual
/-! A slice insertion between zero and the time-step transfer matrix has a sharp top-eigenvalue bound. Work in the actual finite eigenbasis. -/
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

lemma max_raw (H : Panel) (i : H.J) : (basis H).e i ≤ raw H 0 := by
  let j := (listing H).symm i
  have d : Antitone (raw H) := pad_down (fun _ => (basis H).nn _) (sorted H)
  have e : raw H j.val = (basis H).e i := by
    simp [raw,pad,j]
  exact e ▸ d (Nat.zero_le j.val)

lemma cap_power {T : Mat I} (F : YMCS.StripPrice.Cut.Frame T)
    (p : ∀ i, F.e i ≤ C) (U : Mat I) (j : I) (n : ℕ) :
    ((Uᴴ * T^n * U) j j).re ≤ ((Uᴴ * U) j j).re * C^n := by
  have v := Bridge.rayleigh_power F U j 0
  simp only [pow_zero,mul_one] at v
  rw [Bridge.rayleigh_power F U j n,v,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (F.nn i) (p i) n) (sq_nonneg _)

lemma cap_eigen (p : P.PosSemidef) (q : (H.T-P).PosSemidef) (j : H.J) :
    (YMCS.StripPrice.Cut.frame p).e j ≤ raw H 0 := by
  let F := YMCS.StripPrice.Cut.frame p
  have u := cap_power (basis H) (max_raw H) F.U j 1
  rw [pow_one,pow_one,F.left,Matrix.one_apply_eq,Complex.one_re,one_mul] at u
  have v := (Complex.nonneg_iff.mp
    (show 0 ≤ (F.Uᴴ * (H.T-P) * F.U) j j from
      (q.conjTranspose_mul_mul_same F.U).diag_nonneg)).1
  rw [Matrix.mul_sub,Matrix.sub_mul,F.read,YMCS.StripPrice.Cut.diag,Matrix.sub_apply,
    diagonal_apply_eq,Complex.sub_re,Complex.ofReal_re] at v
  exact (sub_nonneg.mp v).trans u

def rotate (H : Panel) (P : Mat H.J) := (basis H).Uᴴ * P * (basis H).U

theorem cap_column (p : P.PosSemidef) (q : (H.T-P).PosSemidef) (j : H.J) :
    ∑ i, ‖rotate H P i j‖^2 ≤ (raw H 0)^2 := by
  let U := (basis H).U
  have w : (rotate H P)ᴴ * rotate H P = Uᴴ * P^2 * U := by
    unfold rotate U
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,p.1.eq,sq,Matrix.mul_assoc,
      ← Matrix.mul_assoc (basis H).U (basis H).Uᴴ,(basis H).right,Matrix.one_mul]
  have v := cap_power (YMCS.StripPrice.Cut.frame p) (cap_eigen p q) U j 2
  rw [← w,YMCS.StripPrice.Cut.col_sq,Complex.ofReal_re,show Uᴴ*U = 1 from (basis H).left,
    Matrix.one_apply_eq,Complex.one_re,one_mul] at v
  exact v

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
