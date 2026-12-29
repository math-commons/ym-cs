import StripCutWordBandEventL2WilsonDispTwistBlockTiny
/-! Find a close rotation for which both signs of the rotated cap have small mass. -/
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
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Block
variable {k : ℤ}

variable {L M : ℕ} {u B : ℝ} {μ : Measure SU} [IsProbabilityMeasure μ]

lemma sum_patch (μ : Measure SU) [IsProbabilityMeasure μ] (h : L ≤ m)
    (q : 32*B*(m:ℝ)^2 < n) :
    (∑ i : Fin L, μ.real (patch n B (grid h i))) ≤ 1 := by
  have a := measureReal_mono (μ:=μ)
    (Set.subset_univ (⋃ i : Fin L, patch n B (grid h i)))
  have d : Pairwise (fun i j => Disjoint (patch n B (grid h i)) (patch n B (grid h j))) :=
    fun _ _ e => packing q ((grid_inj h).ne e)
  rw [measureReal_iUnion_fintype d (fun _ => patch_meas _ _ _),probReal_univ] at a
  exact a

lemma light_pair (μ : Measure SU) [IsProbabilityMeasure μ] (h : L ≤ m)
    (q : 32*B*(m:ℝ)^2 < n) (z : 2 < (L:ℝ)*u) :
    ∃ i : Fin L, μ.real (patch n B (grid h i)) +
      (μ.map Inv.inv).real (patch n B (grid h i)) ≤ u := by
  letI := Measure.isProbabilityMeasure_map (μ:=μ) measurable_inv.aemeasurable
  by_contra! a
  have t := Finset.sum_le_sum (s:=univ) (fun i _ => (a i).le)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib] at t
  linarith only [t,z,sum_patch μ h q,sum_patch (μ.map Inv.inv) h q]

end Block

end Twist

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
