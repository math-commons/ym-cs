import StripCutWordBandEventL2WilsonDispWitness
/-! Extract an actual subsequence of candidate measures, keeping all cutoff constraints. -/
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
def Cluster (F : ℕ → ProbabilityMeasure SU → Prop) (μ : ProbabilityMeasure SU) :=
  ∃ (φ : ℕ → ℕ) (f : ℕ → ProbabilityMeasure SU), StrictMono φ ∧
    (∀ j, F (φ j) (f j)) ∧ Tendsto f atTop (𝓝 μ)

theorem pick_cluster {F : ℕ → ProbabilityMeasure SU → Prop} {u : ℕ → ℕ}
    (d : Tendsto u atTop atTop)
    (h : ∀ᶠ j in atTop, ∃ μ : ProbabilityMeasure SU,
      F j μ ∧ c ≤ response (μ : Measure SU) (u j)) :
    ∃ μ, Cluster F μ ∧ c ≤ (μ : Measure SU).real {1} := by
  obtain ⟨φ,m,hφ⟩ := extraction_of_frequently_atTop h.frequently
  choose f a b using hφ
  obtain ⟨μ,ψ,l,e,r⟩ := subseq_atom (f:=f) (d.comp m.tendsto_atTop)
    (Eventually.of_forall b)
  exact ⟨μ,⟨φ ∘ ψ,f ∘ ψ,m.comp l,fun j => a (ψ j),e⟩,r⟩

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
