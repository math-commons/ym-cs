import StripCutWordBandEventL2WilsonDispTwistFisherThreshold
import StripCutWordBandEventL2WilsonDispTwistBlockOriginal
/-! Nested volume and mesh quantifiers for the Fisher and curvature conclusions. -/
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
namespace Fisher
open Conditional Block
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

variable {l : ℝ}

def Observed (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R l : ℝ) (P Q Z : ℕ → ℝ)
    (i t : ℕ) (o : Fin 2) (u C : ℝ) :=
  ∀ x : Plane.Base (spatialShape α R l t),
    Outcome (Torus.beta g (α t)) k (ticksAt α R l t)
      (leftTime α R l t) (rightTime α R t) x o (2^Conditional.index α R (Z i) t)
      (edgeScale α R P Q i t o) u C

def Necessary (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ) (ψ φ : ℕ → ℕ) :=
  ∃ i u C, 0 < u ∧ 0 < C ∧ ∀ o, 0 < Spatial.width P Q i o →
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
      Observed g k α R (L (φ a)) P Q Z i (ψ t) o u C

theorem necessary (w : Scales α R g L ψ φ) (p : 0 < c)
    (h : Conditional.Survives g k α R L P Q Z ψ φ i c) (y : 0 < Z i) :
    Necessary g k α R L P Q Z ψ φ := by
  let u := 2*Block.amplitude c
  have e : 0 < u := mul_pos (by norm_num) (Block.amplitude_pos p)
  obtain ⟨C,b,D,z⟩ := find_close e
  refine ⟨i,u,C,e,b,?_⟩
  intro o v
  let K := Twist.budget R g (Z i)
  have r₀ : 0 < rate u C := by unfold rate; positivity
  have top := edge_top w v
  filter_upwards [mean_at_all w p h,less_ticks w (Z i)] with a f l
  filter_upwards [f,l,fixed_width w y,Block.ready w v e C K D,top.eventually (eventually_ge_atTop (4*C)),
    top.eventually (eventually_ge_atTop (12*K*C)),(top.atTop_mul_const r₀).eventually
    (eventually_ge_atTop (12*K))] with t q r m d c₀ c₁ c₂
  intro x
  have j := (bracket _ _ _ _).1.trans_lt r
  apply Fisher.threshold k (leftTime α R (L (φ a)) (ψ t)) (rightTime α R (ψ t))
    e b D z (w.beta t) (budget_pos w.length w.coupling y).le j m d.1 d.2.1 c₀ c₁ _ (q o x)
  rw [mul_comm (rate u C)]
  exact c₂

end Fisher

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
