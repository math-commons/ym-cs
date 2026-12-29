import StripCutWordBandPoint
/-! Positive spectral weights at one fixed total length. Their four monomials read four different separations in that same trace. -/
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
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}

def ratioPower (H : Panel) (s : ℕ) (i : H.J) := (basis H).e i ^ s

def weight (H : Panel) (P : Mat H.J) (m n : ℕ) (i j : H.J) :=
  (basis H).e i ^ (m+1) * (basis H).e j ^ (n+1) * ‖Cutoff.rotate H P j i‖^2

def total (H : Panel) (P : Mat H.J) (m n s : ℕ) (f : ℝ → ℝ → ℝ) :=
  ∑ i, ∑ j, weight H P m n i j * f (ratioPower H s i) (ratioPower H s j)

lemma weight_nonneg (P : Mat H.J) (i j : H.J) :
    0 ≤ weight H P m n i j :=
  mul_nonneg (mul_nonneg (pow_nonneg ((basis H).nn _) _)
    (pow_nonneg ((basis H).nn _) _)) (sq_nonneg _)

lemma power_nn (i : H.J) : 0 ≤ ratioPower H s i :=
  pow_nonneg ((basis H).nn _) _

lemma moment (P : Mat H.J) (m n s x y : ℕ) :
    (reflected H P (m+x*s+1) (n+y*s+1)).re =
      total H P m n s (fun a b => a^x*b^y) := by
  rw [expand_trace,Complex.ofReal_re,total]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show m+x*s+1 = m+1+s*x by ring,show n+y*s+1 = n+1+s*y by ring]
  simp only [weight,ratioPower,pow_add,pow_mul]
  ring

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
