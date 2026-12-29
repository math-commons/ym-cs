import StripCutWordBandEventL2WilsonDispSpread
/-! The single-edge cost lies between zero and one, continuously in all links. Its vanishing is testable without normalization. -/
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

lemma mean_nonneg {f : J → ℝ} (p : ∀ i, 0 ≤ f i) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun i _ => p i) (Nat.cast_nonneg _)

lemma mean_cont {Z : Type} [TopologicalSpace Z] (f : Z → J → ℝ) (h : ∀ j, Continuous fun z => f z j) :
    Continuous (fun z => mean (f z)) :=
  (continuous_finsetSum _ fun j _ => h j).div_const _

lemma loss_nonneg [Nonempty J] (U : J → SU) : 0 ≤ loss U := by
  rw [loss_eq]
  exact mean_nonneg fun _ => mean_nonneg fun _ =>
    sub_nonneg.mpr ((le_abs_self _).trans (half_bounds _))

lemma loss_le (U : J → SU) : loss U ≤ 1 := by
  obtain ⟨k,_,G,e⟩ := factor U
  exact sub_nonneg.mp ((sq_nonneg k).trans_eq (amplitude e))

lemma loss_cont {Z : Type} [TopologicalSpace Z] {U : Z → J → SU}
    (h : ∀ j, Continuous fun x => U x j) : Continuous fun x => loss (U x) := by
  unfold loss
  exact continuous_const.sub (mean_cont _ fun i => mean_cont _ fun j =>
    continuous_half.comp ((h i).inv.mul (h j)))

lemma loss_constant [Nonempty J] (A : SU) : loss (fun _ : J => A) = 0 := by
  simp [loss_eq,half_one,mean]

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
