import StripCutWordBandEventL2WilsonDispSlope
/-! A surviving signal forces a fixed positive probability of bounded dispersion. Escape on cofinal nested indices at every label therefore rules out excitation. -/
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

def Retention (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (M p : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, p ≤ massAt g k α R L P Q Z ψ φ i a t M

theorem hit_mass (w : Scales α R g L ψ φ) (p : 0 < c)
    (h : Hit g k α R L P Q Z ψ φ i c) {M : ℝ} (u : -Real.log (8*c^2) ≤ M) :
    Retention g k α R L P Q Z ψ φ i M (8*c^2) := by
  have q : exp (-M) ≤ 8*c^2 := by
    exact (Real.exp_le_exp.mpr (show -M ≤ Real.log (8*c^2) by linarith only [u])).trans_eq
      (Real.exp_log (by positivity))
  filter_upwards [h,slope_loss w k P Q Z i 0] with a x y
  filter_upwards [x,y] with t b v
  obtain ⟨s,l⟩ := b
  have e := v s
  norm_num at e
  have j := (compare_mass w k P Q Z i a t M).2
  linarith only [pow_le_pow_left₀ p.le l 2,e,j,q]

theorem required_mass (w : Scales α R g L ψ φ)
    (b : Detection g k α R L P Q Z ψ φ A) (h : Excited A) :
    ∃ i M p, 0 < M ∧ 0 < p ∧ Retention g k α R L P Q Z ψ φ i M p := by
  obtain ⟨i,c,p,y⟩ := b.mass.mp h
  exact ⟨i,max 1 (-Real.log (8*c^2)),8*c^2,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    by positivity,hit_mass w p (often_hit p y) (le_max_right _ _)⟩

def Escapes (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) :=
  ∀ i M p, 0 < M → 0 < p → ∃ᶠ a in atTop, ∃ᶠ t in atTop,
    massAt g k α R L P Q Z ψ φ i a t M < p

theorem escape_obstruction (w : Scales α R g L ψ φ)
    (b : Detection g k α R L P Q Z ψ φ A) (u : Escapes g k α R L P Q Z ψ φ) :
    ¬ Excited A := by
  intro e
  obtain ⟨i,M,p,j,q,h⟩ := required_mass w b e
  obtain ⟨a,y,z⟩ := ((u i M p j q).and_eventually h).exists
  obtain ⟨t,f,l⟩ := (y.and_eventually z).exists
  exact f.not_ge l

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
