import StripCutWordBandEventL2WilsonCaps
/-! A proportion of exceptional paths is allowed. The proportion and slope threshold may both be the target exponential, with no simultaneous cutoff required across delays. -/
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

def Rare (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i r : ℕ, ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    fraction (pathSlope g k α R L P Q Z ψ φ i r a t) (exp (-m)^(2*r)) ≤ exp (-m)^(2*r)

theorem path_rare (h : PathCaps g k α R L P Q Z ψ φ m₀) :
    Rare g k α R L P Q Z ψ φ m₀ := by
  intro i r
  have p := pow_pos (exp_pos (-m₀)) (2*r)
  filter_upwards [h i r _ p] with a y
  filter_upwards [y] with t e
  have v : ∀ s, pathSlope g k α R L P Q Z ψ φ i r a t s ≤ exp (-m₀)^(2*r) :=
    fun s => (e s).trans (by linarith only)
  rw [fraction_zero v]
  exact p.le

theorem rare_decay (w : Scales α R g L ψ φ) (h : Rare g k α R L P Q Z ψ φ m₀) :
    Decays g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ speed m₀ := by
  intro i
  refine ⟨3,by norm_num,fun r => ?_⟩
  filter_upwards [h i r,path_bounded w k P Q Z i r,path_mean w k P Q Z i r] with a x y z
  filter_upwards [x,y,z] with t e f u
  have p := pow_pos (exp_pos (-m₀)) (2*r)
  rw [u]
  linarith only [tail_mean p.le f,e,p]

theorem rare_gap (w : Scales α R g L ψ φ)
    (b : LinkTests g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A)
    (p : 0 < m₀) (h : Rare g k α R L P Q Z ψ φ m₀) : Gap A m₀ :=
  (b.signed m₀ p).mpr (rare_decay w h)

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
