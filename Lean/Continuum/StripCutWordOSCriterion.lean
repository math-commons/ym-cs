import StripCutWordOSDecay
import StripCutMixDiag
/-! The semigroup estimate on the separated space is equivalent to the common spectral exclusion interval. -/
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
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A : Law}
variable {m : ℝ} {V : Mixed.Table}

def anchor (A : Law) (i : ℕ) : Point A := ⟨i,1/2,by norm_num⟩

lemma anchor_energy (p : AtInfinity A.data V) (i n : ℕ) :
    ‖T ((n:ℝ≥0)/2) (center (state (anchor A i)))‖^2 =
      (remainder A.data V ((n:ℝ)+1) i i).re := by
  rw [center_energy p]
  simp only [anchor,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_ofNat,
    show (1:ℝ)/2+1/2+((n:ℝ)/2+n/2) = n+1 by ring]

theorem spectral_of_gap (h : Gap A m) : Spectral A.data (2*m) := by
  obtain ⟨V,v,_⟩ := A.spectral.vacuum
  refine diagonal_gap A.spectral v fun i => ⟨‖center (state (anchor A i))‖^2,fun n => ?_⟩
  rw [← anchor_energy v]
  have e := pow_le_pow_left₀ (norm_nonneg _) (h ((n:ℝ≥0)/2) (state (anchor A i))) 2
  rw [mul_pow,pow_two (exp _),← exp_add,NNReal.coe_div,NNReal.coe_natCast,
    NNReal.coe_ofNat,show -((n:ℝ)/2)*m + -(n/2)*m = -(n:ℝ)*m by ring] at e
  exact e

theorem gap_iff : Gap A m ↔ Spectral A.data (2*m) :=
  ⟨spectral_of_gap,gap_of_spectral⟩

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
