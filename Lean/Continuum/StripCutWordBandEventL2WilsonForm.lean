import StripCutWordBandEventL2WilsonGain
/-! Evaluate any finite linear combination using a vector of first responses and a matrix of second moments. The matrix may be singular. -/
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
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
variable {ι : Type} (b : ι → C(X,ℝ)) (F : Finset ι) (d : ι → ℝ)

def linear : C(X,ℝ) := ⟨fun x => ∑ i ∈ F, d i * b i x, by fun_prop⟩

def quadraticForm {ι : Type} (F : Finset ι) (d v : ι → ℝ) (G : ι → ι → ℝ) :=
  2*(∑ i ∈ F, d i * v i) - ∑ i ∈ F, ∑ j ∈ F, d i * d j * G i j

def gram (ρ : Measure X) (i j : ι) := ∫ x, b i x * b j x ∂ρ

def moment (ρ : Measure X) (ν : SignedMeasure X) (i : ι) := score ρ (ν.rnDeriv ρ) (b i)

omit [CompactSpace X] [BorelSpace X] [MeasurableSpace X] in
lemma square_linear (x : X) :
    linear b F d x ^ 2 = ∑ i ∈ F, ∑ j ∈ F, d i * d j * (b i x * b j x) := by
  simp only [linear,ContinuousMap.coe_mk,sq,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma score_linear (ρ : Measure X) (ν : SignedMeasure X) :
    score ρ (ν.rnDeriv ρ) (linear b F d) = ∑ i ∈ F, d i * moment b ρ ν i := by
  have a : (fun x => linear b F d x * ν.rnDeriv ρ x) =
      fun x => ∑ i ∈ F, d i * (b i x * ν.rnDeriv ρ x) := by
    funext x
    simp only [linear,ContinuousMap.coe_mk,Finset.sum_mul,mul_assoc]
  unfold score
  rw [a,integral_finsetSum _ fun i _ => (test_int ν ρ (b i)).const_mul (d i)]
  simp only [integral_const_mul,moment,score]

lemma energy_linear [IsFiniteMeasure ρ] :
    information ρ (linear b F d) = ∑ i ∈ F, ∑ j ∈ F, d i * d j * gram b ρ i j := by
  have z (i j : ι) : Integrable (fun x => d i * d j * (b i x * b j x)) ρ :=
    (integrable_test (b i * b j)).const_mul _
  unfold information
  simp_rw [square_linear]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => z i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => z i j]
  simp only [integral_const_mul,gram]

theorem gain_form (e : Valid ρ ν) :
    gain ρ ν (linear b F d) = quadraticForm F d (moment b ρ ν) (gram b ρ) := by
  letI := e.prob
  rw [gain,score_linear,energy_linear,quadraticForm]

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
