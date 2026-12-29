import StripCutWordBandEventL2WilsonDispGrowth
import StripCutWordBandEventL2WilsonDispCritical
import StripCutWordBandEventL2WilsonDispPoint
import Mathlib.MeasureTheory.Measure.Prokhorov
/-! A persistent path response forces strip concentration in every weak limit along diverging perimeters. -/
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
open scoped BoundedContinuousFunction

theorem weak_atom {μ : ProbabilityMeasure SU} {f : ℕ → ProbabilityMeasure SU} {n : ℕ → ℕ}
    (h : Tendsto f atTop (𝓝 μ)) (d : Tendsto n atTop atTop)
    (e : ∀ᶠ i in atTop, c ≤ response (f i : Measure SU) (n i)) :
    c ≤ (μ : Measure SU).real {1} := by
  refine ge_of_tendsto (atom _) (Eventually.of_forall fun m => ?_)
  let g : SU →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (profile m)
    (profile_cont m) 1 (fun x => (Real.norm_of_nonneg (show 0 ≤ profile m x from
      (exp_pos _).le)).trans_le (profile_le m x))
  have t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g
  refine ge_of_tendsto t ?_
  filter_upwards [e,d.eventually (eventually_ge_atTop m)] with i q l
  exact q.trans (integral_mono (profile_int (f i : Measure SU) (n i))
    (profile_int (f i : Measure SU) m) (fun A => profile_mono A l))

theorem subseq_atom {f : ℕ → ProbabilityMeasure SU} {n : ℕ → ℕ}
    (d : Tendsto n atTop atTop)
    (e : ∀ᶠ i in atTop, c ≤ response (f i : Measure SU) (n i)) :
    ∃ (μ : ProbabilityMeasure SU) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (f ∘ φ) atTop (𝓝 μ) ∧ c ≤ (μ : Measure SU).real {1} := by
  obtain ⟨μ,φ,m,t⟩ := CompactSpace.tendsto_subseq f
  exact ⟨μ,φ,m,t,weak_atom t (d.comp m.tendsto_atTop) (m.tendsto_atTop.eventually e)⟩

open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

theorem forced (w : Scales α R g L ψ φ) (p : 0 < c) (h : Hit g k α R L P Q Z ψ φ i c) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ x o d,
      ticksAt α R (Z i) (ψ t) ≤ d ∧ d ≤ 2*ticksAt α R (Z i) (ψ t) ∧
      16*c^2 ≤ response (stripLaw g k α R (L (φ a)) (ψ t) x o d)
        (perimeterSize α R P Q i (ψ t)) := by
  filter_upwards [h,slope_loss w k P Q Z i 0,envelope w k P Q Z i] with a b y z
  filter_upwards [b,y,z] with t f u v
  obtain ⟨s,j⟩ := f
  obtain ⟨x,o,d,l,r,q⟩ := v
  have e := (u s).trans q
  norm_num at e
  exact ⟨x,o,d,l,r,by linarith only [pow_le_pow_left₀ p.le j 2,e]⟩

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
