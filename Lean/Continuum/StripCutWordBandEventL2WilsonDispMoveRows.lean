import StripCutWordBandEventL2WilsonDispOuter
/-! A coupling with injective projections onto the two staple choices has a pair with small sum of mean squared distances. -/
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
namespace Spatial
open Rigid Rectangle
variable {β : ℝ} {A B : ℕ}

variable [Fintype I]

lemma image_sum (f : J → ℝ) (p : ∀ j, 0 ≤ f j)
    (a : I → J) (h : Function.Injective a) :
    (∑ i, f (a i)) ≤ ∑ j, f j := by
  rw [← sum_image (f:=f) (s:=univ) h.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => p j)

theorem two_rows [Nonempty J] [Nonempty I] (f : J → ℝ) (p : ∀ j, 0 ≤ f j)
    {a b : I → J} (h : Function.Injective a) (k : Function.Injective b)
    (s : Fintype.card J ≤ 4*Fintype.card I) :
    ∃ i, f (a i)+f (b i) ≤ 8 * mean f := by
  obtain ⟨i,_,e⟩ := pick_low (univ_nonempty (α:=I)) (fun i => f (a i)+f (b i))
  rw [card_univ,sum_add_distrib] at e
  have q : (Fintype.card J:ℝ) ≤ 4*(Fintype.card I:ℝ) := by exact_mod_cast s
  have z : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  refine ⟨i,?_⟩
  rw [mean,← mul_div_assoc,le_div_iff₀ z]
  linarith only [e,image_sum f p a h,image_sum f p b k,
    mul_le_mul_of_nonneg_left q (add_nonneg (p (a i)) (p (b i)))]

end Spatial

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
