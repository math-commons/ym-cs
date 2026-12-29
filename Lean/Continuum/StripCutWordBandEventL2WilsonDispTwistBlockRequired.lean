import StripCutWordBandEventL2WilsonDispTwistBlockRefine
/-! The signed determinant must react to small bends at every base of the strip. -/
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

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {o : Fin 2}
open Conditional
variable {M : ℕ} {u r s : ℝ}

def jumpsAt (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R l : ℝ) (P Q Z : ℕ → ℝ)
    (i t : ℕ) (o : Fin 2) (u C : ℝ) :=
  ∀ x : Plane.Base (spatialShape α R l t),
    Jump (Torus.beta g (α t)) k (ticksAt α R l t)
      (leftTime α R l t) (rightTime α R t) x o (2^Conditional.index α R (Z i) t)
      (edgeScale α R P Q i t o) u C (budget R g (Z i))

theorem reactions (w : Scales α R g L ψ φ) (p : 0 < c)
    (h : Conditional.Survives g k α R L P Q Z ψ φ i c) (y : 0 < Z i) :
    ∃ C > 0, ∀ o, 0 < Spatial.width P Q i o →
      ∀ᶠ a in atTop, ∀ᶠ t in atTop,
        jumpsAt g k α R (L (φ a)) P Q Z i (ψ t) o (amplitude c) C := by
  have e := mul_pos (by norm_num : (0:ℝ) < 2) (amplitude_pos p)
  obtain ⟨C,b,D,z⟩ := impact e
  refine ⟨C,b,?_⟩
  intro o v
  filter_upwards [mean_at_all w p h,less_ticks w (Z i)] with a f l
  filter_upwards [f,l,fixed_width w y,ready w v e C (budget R g (Z i)) D] with t q r m d
  intro x
  have j := (bracket _ _ _ _).1.trans_lt r
  have u := z _ d.1 _ (w.beta t) k _ (leftTime α R (L (φ a)) (ψ t)) (rightTime α R (ψ t))
    _ x o j (q o x)
  have a₀ := u.jump (w.beta t) (budget_pos w.length w.coupling y).le m d.2.1 d.2.2
  rw [show 2*amplitude c/2 = amplitude c by ring] at a₀
  exact a₀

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
