import StripCutWordBandEventL2WilsonDispTwistCondDirect
import StripCutWordBandEventL2WilsonDispTwistFixed
/-! A fixed physical label and positive signal force all sufficiently fine cutoffs to pass the trace tests. -/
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
namespace Conditional
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {o : Fin 2}

structure Required (β : ℝ) (k : ℤ) (F : Field N → SU)
    (μ ν : Measure SU) (n : ℕ) (u H : ℝ) : Prop extends Certificate β k F μ ν n u H where
  same : ratioAt β k (halfTrace ∘ F) =ᵐ[pureLaw N β] ratioAt β k F
  projected : ∀ b : ℝ, b ≤ cutoff u H → u/2 ≤ projectedTail β k F b
  raw : u/2 ≤ (∫ x in (F ⁻¹' cap n (-16*Real.log u)) ∩ high (realTilt β k) (cutoff u H),
    realTilt β k x ∂pureLaw N β)

def RequiredAt (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (u : ℝ) (a t : ℕ) (o : Fin 2) :=
  let n := edgeScale α R P Q i (ψ t) o
  Required (Torus.beta g (α (ψ t))) k (observe α R (L (φ a)) (Z i) (ψ t) o)
    (fixedLaw g 0 α R L (Z i) ψ φ a t o) (fixedLaw g k α R L (Z i) ψ φ a t o)
    n u (scale3 n * price (budget R g (Z i)))

theorem necessary (w : Scales α R g L ψ φ) (u : ∀ i, 0 < Z i)
    (d : Detection g k α R L P Q Z ψ φ A₀) (h : Excited A₀) :
    ∃ i v, 0 < v ∧ ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ o,
      RequiredAt g k α R L P Q Z ψ φ i v a t o := by
  obtain ⟨i,c,p,y⟩ := d.mass.mp h
  have r := often_hit p y
  refine ⟨i,8*c^2,by positivity,?_⟩
  filter_upwards [prescribed w (u i) p r,physical w (u i) p r] with a f b
  filter_upwards [f,b] with t e l
  intro o
  let m := leftTime α R (L (φ a)) (ψ t)
  let n := rightTime α R (ψ t)
  have z := (strip_cont (N:=spatialShape α R (L (φ a)) (ψ t)) (0,0) o
    (2^index α R (Z i) (ψ t))).measurable
  exact ⟨l o,trace_exact (w.beta t) k m n z (strip_based _ _ _),
    fun _ j => field_tail (w.beta t) k m n z (e o) j,bare_tail (w.beta t) k m n z (e o)⟩

end Conditional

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
