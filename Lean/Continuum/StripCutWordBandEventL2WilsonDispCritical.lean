import StripCutWordBandEventL2WilsonDispSuppression
/-! Any cap bound witnessing a surviving slope must grow at least like the perimeter to the power three halves. Arbitrarily small relative constants on cofinal cutoffs force triviality. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

def Critical (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (b : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ C, 1 ≤ C → Window g k α R L P Q Z ψ φ i a t C →
    b * scale3 (perimeterSize α R P Q i (ψ t)) ≤ C

def Subcritical (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) :=
  ∀ i, ∀ b > 0, ∃ᶠ a in atTop, ∃ᶠ t in atTop, ∃ C,
    1 ≤ C ∧ Window g k α R L P Q Z ψ φ i a t C ∧
      C < b * scale3 (perimeterSize α R P Q i (ψ t))

theorem critical_hit (w : Scales α R g L ψ φ) (p : 0 < c)
    (h : Hit g k α R L P Q Z ψ φ i c) :
    Critical g k α R L P Q Z ψ φ i (8*c^2) := by
  filter_upwards [h,suppressed w k P Q Z i 0] with a b y
  filter_upwards [b,y] with t e z
  intro C q u
  obtain ⟨s,d⟩ := e
  have v := z C q u s
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le d 2)
    (scale3_nn (perimeterSize α R P Q i (ψ t)))
  norm_num at v
  linarith only [v,l]

theorem critical_signal (w : Scales α R g L ψ φ)
    (b : Detection g k α R L P Q Z ψ φ A) (h : Excited A) :
    ∃ i c, 0 < c ∧ Critical g k α R L P Q Z ψ φ i c := by
  obtain ⟨i,c,p,y⟩ := b.mass.mp h
  exact ⟨i,8*c^2,by positivity,critical_hit w p (often_hit p y)⟩

theorem subcritical_obstruction (w : Scales α R g L ψ φ)
    (b : Detection g k α R L P Q Z ψ φ A) (u : Subcritical g k α R L P Q Z ψ φ) :
    ¬ Excited A := by
  intro h
  obtain ⟨i,c,p,q⟩ := critical_signal w b h
  obtain ⟨a,y,z⟩ := ((u i c p).and_eventually q).exists
  obtain ⟨t,⟨C,r,v,d⟩,l⟩ := (y.and_eventually z).exists
  exact d.not_ge (l C r v)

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
