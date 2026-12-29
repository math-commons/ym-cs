import StripCutWordBandEventL2WilsonDispTwistCondSelected
/-! Divergence of the quantitative threshold for any side of positive physical length. -/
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

def along (P : ℕ → ℝ) (i : ℕ) : Fin 2 := if 0 < P i then 0 else 1

lemma along_pos (v : 0 < P i ∨ 0 < Q i) : 0 < Spatial.width P Q i (along P i) := by
  by_cases y : 0 < P i
  · simp [Spatial.width,along,y]
  simpa [Spatial.width,along,y] using (v.resolve_left y)

theorem edge_grow (w : Scales α R g L ψ φ) (v : 0 < Spatial.width P Q i o) :
    Tendsto (fun t => scale3 (edgeScale α R P Q i (ψ t) o)) atTop atTop := by
  apply (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
  apply Real.tendsto_sqrt_atTop.comp
  apply tendsto_atTop_mono _ (ticks_grow w v)
  intro t
  simp only [edgeScale,Nat.cast_le]
  omega

theorem cutoff_grow (w : Scales α R g L ψ φ) (v : 0 < Spatial.width P Q i o) (z : ℝ)
    {u : ℝ} (p : 0 < u) :
    Tendsto (fun t => cutoff u (scale3 (edgeScale α R P Q i (ψ t) o) *
      price (budget R g z))) atTop atTop := by
  have e := ((edge_grow w v).atTop_mul_const (price_pos (budget R g z))).atTop_mul_const
    (pow_pos p 2)
  simp only [cutoff,div_eq_mul_inv]
  exact e.atTop_mul_const (inv_pos.mpr (mul_pos (by norm_num) haarCost_pos))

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
