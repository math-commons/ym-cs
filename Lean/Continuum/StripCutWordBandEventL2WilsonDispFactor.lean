import StripCutWordBandEventL2WilsonObstruction
/-! A finite average of SU(2) transports is a nonnegative scalar times one transport. The zero case has an explicit fallback. -/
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
namespace Dispersion
variable {J I : Type} [Fintype J]

def average (U : J → SU) : Torus.Block :=
  (Fintype.card J : ℝ)⁻¹ • (∑ j, (U j).val)

lemma average_form (U : J → SU) : ∃ z, average U = pairQ z := by
  refine ⟨(Fintype.card J : ℝ)⁻¹ • ∑ j, ((U j).val 0 0,(U j).val 0 1),?_⟩
  rw [map_smul,map_sum]
  simp only [pair_recovers,average]

theorem factor (U : J → SU) : ∃ k : ℝ, 0 ≤ k ∧ ∃ H : SU, average U = k • H.val := by
  obtain ⟨z,e⟩ := average_form U
  rw [e]
  by_cases q : z = 0
  · exact ⟨0,le_rfl,1,by rw [q,map_zero,zero_smul]⟩
  have h := pair_pos q
  let k := Prediction.size (pairQ z)
  have p : 0 < k := Real.sqrt_pos.mpr h
  let H : SU := ⟨_,pair_normalize (pair_form z) h⟩
  refine ⟨k,p.le,H,?_⟩
  change pairQ z = k • ((k:ℂ)⁻¹ • pairQ z)
  rw [← Complex.coe_smul,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne'),one_smul]

end Dispersion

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
