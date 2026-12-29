import StripCutWordBandEventL2WilsonDispTwistPhysical
/-! No excited vector survives in the selected level-zero family with a fixed positive physical smearing radius and a positive side at every label. -/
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
open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

theorem vanishing (w : Scales α R g L ψ φ) (u : 0 < Z i)
    (v : 0 < P i ∨ 0 < Q i) (p : 0 < c) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, laplaceAt g 0 α R L P Q Z ψ φ i a t < c := by
  have b := mul_pos (price_pos (budget R g (Z i))) p
  have e := ((scale_grow w v).atTop_mul_const b).eventually (eventually_gt_atTop (2*(256:ℝ)^3))
  filter_upwards [decay w u P Q] with a q
  filter_upwards [q,e] with t l h
  by_contra! y
  exact h.not_ge ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left y (price_pos _).le) (scale3_nn _)).trans l)

theorem no_hit (w : Scales α R g L ψ φ) (u : 0 < Z i)
    (v : 0 < P i ∨ 0 < Q i) (p : 0 < c) : ¬ Hit g 0 α R L P Q Z ψ φ i c := by
  intro h
  obtain ⟨a,f,d,y⟩ := (h.and ((slope_loss w 0 P Q Z i 0).and
    (vanishing w u v (show 0 < 16*c^2 by positivity)))).exists
  obtain ⟨t,⟨s,l⟩,b,q⟩ := (f.and (d.and y)).exists
  have e := (b s).trans_lt q
  norm_num at e
  linarith only [pow_le_pow_left₀ p.le l 2,e]

theorem no_excitation (w : Scales α R g L ψ φ) (u : ∀ i, 0 < Z i)
    (v : ∀ i, 0 < P i ∨ 0 < Q i)
    (b : Detection g 0 α R L P Q Z ψ φ A₀) : ¬ Excited A₀ := by
  intro h
  obtain ⟨i,c,p,y⟩ := b.mass.mp h
  exact no_hit w (u i) (v i) p (often_hit p y)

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
