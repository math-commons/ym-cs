import StripCutWordBandEventL2WilsonDispTangent
import StripCutWordBandEventL2WilsonDispProfile
/-! The spatial damping is bounded above by one smooth test of one ordinary thin strip chosen before sampling the spatial field. -/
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
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}
variable [IsFiniteMeasure μ₀] {E : Finset (Plane.Edge N)}

open Rectangle

theorem single_strip (r : ℕ) (u : E.Nonempty) :
    ∃ (x : Plane.Base N) (a : Fin 2) (d : ℕ), r ≤ d ∧ d ≤ 2*r ∧
    damping μ₀ r E ≤ response (μ₀.map (stripLoop x a d)) E.card := by
  obtain ⟨e,_,i,j,h,y,q⟩ := pair_exponential (μ₀:=μ₀) r u
  let x := Rectangle.start e.1 (Rectangle.across e.2) j.val
  refine ⟨x,e.2,j.val+i.val,by omega,by omega,?_⟩
  rw [response,integral_map (strip_cont _ _ _).measurable.aemeasurable
    (profile_cont _).aestronglyMeasurable]
  refine q.trans_eq (integral_congr_ae (.of_forall fun X => ?_))
  simp only [deficit_thin,thin_loop,profile,stripLoop,x]
  split <;> rfl

open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

theorem envelope (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ x o d,
      ticksAt α R (Z i) (ψ t) ≤ d ∧ d ≤ 2 * ticksAt α R (Z i) (ψ t) ∧
      laplaceAt g k α R L P Q Z ψ φ i a t ≤
        response (stripLaw g k α R (L (φ a)) (ψ t) x o d) (perimeterSize α R P Q i (ψ t)) := by
  filter_upwards [fits_rim w P Q i] with a y
  filter_upwards [y] with t f
  let E := rim α R L P Q ψ φ i a t
  have j : E.Nonempty := by
    apply Finset.card_pos.mp
    rw [show E.card = _ from f.2]
    have := positive_ticks α R (P i) (ψ t)
    omega
  let μ := spatialLaw g k α R (L (φ a)) 0 (ψ t)
  letI : IsProbabilityMeasure μ := law_probability (w.beta t) k _ _ _ _
  have v := single_strip (μ₀:=μ) (ticksAt α R (Z i) (ψ t)) j
  rw [show E.card = perimeterSize α R P Q i (ψ t) from f.2] at v
  exact v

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
