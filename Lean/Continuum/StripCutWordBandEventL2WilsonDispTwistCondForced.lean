import StripCutWordBandEventL2WilsonDispTwistCondIndex
/-! Positive responses force mass on a predetermined rare cap in each orientation. -/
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


def fixedLaw (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L : ℕ → ℝ) (z : ℝ)
    (ψ φ : ℕ → ℕ) (a t : ℕ) (o : Fin 2) :=
  probeLaw g k α R L ψ φ a t o (2^index α R z (ψ t))

theorem prescribed (w : Scales α R g L ψ φ) (u : 0 < Z i) (p : 0 < c)
    (h : Hit g k α R L P Q Z ψ φ i c) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ o : Fin 2,
      let n := edgeScale α R P Q i (ψ t) o
      Rare (fixedLaw g 0 α R L (Z i) ψ φ a t o) (fixedLaw g k α R L (Z i) ψ φ a t o)
        (cap n (-16*Real.log (8*c^2))) (8*c^2) (scale3 n * price (budget R g (Z i))) := by
  filter_upwards [all_lengths w p h,less_ticks w (Z i)] with a f b
  filter_upwards [fixed_width w u,f,b] with t y v e
  intro o n
  let j := index α R (Z i) (ψ t)
  have l : 2^j ≤ ticksAt α R (Z i) (ψ t) := (bracket _ _ _ _).1
  refine ⟨cap_meas _ _,by positivity,mul_nonneg (scale3_nn _) (price_pos _).le,
    (v o (2^j) (by omega)).2,?_⟩
  haveI := probe_probability w 0 a t o (2^j)
  have q := profile_lower (μ:=probeLaw g 0 α R L ψ φ a t o (2^j)) n (-16*Real.log (8*c^2))
  rw [show -(-16*Real.log (8*c^2)/16) = Real.log (8*c^2) by ring,Real.exp_log
    (by positivity)] at q
  have j₀ : price (budget R g (Z i)) * response (probeLaw g 0 α R L ψ φ a t o (2^j)) n ≤
      response Torus.haar n :=
    law_bound (w.beta t) (budget_pos w.length w.coupling u).le y (l.trans_lt e) _ _ (0,0) o n
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left q
    (price_pos _).le).trans j₀) (scale3_nn _)).trans (haar_profile n)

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
