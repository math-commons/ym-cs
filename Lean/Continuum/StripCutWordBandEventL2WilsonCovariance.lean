import StripCutWordBandEventL2WilsonResult
/-! The one-slice variance of an average of masks equals the mean covariance of two independently chosen masks, including identical choices. -/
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
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
variable {J : Type} [Fintype J]

def covariance (ρ : Measure X) (f g : Mask X) :=
  (∫ x, f.f x * g.f x ∂ρ) - (∫ x, f.f x ∂ρ)*(∫ x, g.f x ∂ρ)

lemma two_means (f g : J → ℝ) :
    mean (fun ij : J × J => f ij.1 * g ij.2) = mean f * mean g := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma integral_mean {f : J → X → ℝ} (h : ∀ j, Integrable (f j) ρ) :
    (∫ x, mean fun j => f j x ∂ρ) = mean (fun j => ∫ x, f j x ∂ρ) := by
  simp only [mean,integral_div,integral_finsetSum _ fun j _ => h j]

lemma spread_mean [IsProbabilityMeasure ρ] (f : J → Mask X) :
    spread ρ (fun x => mean fun i => (f i).f x) =
      mean (fun ij : J × J => covariance ρ (f ij.1) (f ij.2)) := by
  have t (x : X) : (mean fun i => (f i).f x)^2 =
      mean (fun ij : J × J => (f ij.1).f x * (f ij.2).f x) := by
    rw [sq]
    exact (two_means (fun i => (f i).f x) (fun i => (f i).f x)).symm
  have z (ij : J × J) : Integrable (fun x => (f ij.1).f x * (f ij.2).f x) ρ :=
    mask_int ρ ((f ij.1).mul (f ij.2))
  unfold spread
  simp_rw [t]
  rw [integral_mean z,integral_mean (f:=fun i => (f i).f) (fun i => mask_int ρ (f i)),sq,← two_means]
  simp only [covariance,mean,Finset.sum_sub_distrib,sub_div]

lemma covariance_le [IsProbabilityMeasure ρ] (f g : Mask X) : covariance ρ f g ≤ 1 := by
  refine (sub_le_self _ (mul_nonneg (integral_nonneg f.pos) (integral_nonneg g.pos))).trans ?_
  have h := integral_mono (mask_int ρ (f.mul g)) (integrable_const (1:ℝ)) (f.mul g).hi
  simpa only [integral_const,probReal_univ,one_smul,Mask.mul] using h

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
