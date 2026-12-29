import StripCutWordBandEventL2WilsonFrequent
/-! Failure of the claimed gap forces a fixed label to have a positive response at every delay at a strictly slower rate. The lower bound comes from a single spectral interval. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

lemma eventually_above {f : ℕ → ℕ → ℝ} (h : Nested f x) (u : c < x) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, c < f a t := by
  obtain ⟨_,b,d⟩ := h
  filter_upwards [b.eventually (lt_mem_nhds u),d] with a q y
  exact y.eventually (lt_mem_nhds q)

theorem lower_rate (w : Scales α R g L ψ φ)
    (v : Late g k V (fun _ => 0) ψ φ A Nat.succ)
    (u : ∀ s, T s (origin A 0) = origin A 0) (p : 0 < m₀) (h : ¬ Gap A m₀) :
    ∃ i l b, exp (-m₀) < l ∧ 0 < b ∧ ∀ r : ℕ, ∀ᶠ a in atTop, ∀ᶠ t in atTop,
      b*l^(2*r) ≤ readout g k V (fun _ => 0) ψ φ i r speed a t := by
  have d := mt (v.gap w u p).mpr h
  unfold Exclusion at d
  push Not at d
  obtain ⟨i,l,y,a,j,κ,q,f⟩ := d
  have z := (exp_pos _).trans a
  have e := sub_pos.mpr j
  refine ⟨i,l,(1-y)^2*κ/2,a,by positivity,fun r => ?_⟩
  have x : l^(2*r)*(1-y)^2*κ ≤ Mixed.step A.data (i+1) (2*r+1) -
      Mixed.step A.data (i+1) (2*r+2) :=
    le_of_not_gt fun b => f (v.small_of_bend w z j b)
  have g₀ : (1-y)^2*κ/2*l^(2*r) < Mixed.step A.data (i+1) (2*r+1) := by
    have y₀ : 0 < l^(2*r)*(1-y)^2*κ := by positivity
    linarith only [x,y₀,(step_decreases A (i+1) (2*r+1)).1]
  filter_upwards [eventually_above (v.ahead i r) g₀] with n t
  filter_upwards [t] with m k₀
  exact k₀.le.trans (w.bounds k V (fun _ => 0) i r n m).1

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
