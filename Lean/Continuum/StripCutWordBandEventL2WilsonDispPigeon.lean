import StripCutWordBandEventL2WilsonDispSlope
/-! A deterministic choice with a small conditional mean can be made from any fixed positive proportion of the indices. This requires no independence assumption on the fields. -/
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

lemma pick_low {E : Finset I} (u : E.Nonempty) (f : I → ℝ) :
    ∃ i ∈ E, (E.card:ℝ) * f i ≤ ∑ i ∈ E, f i := by
  obtain ⟨i,p,q⟩ := exists_min_image E f u
  exact ⟨i,p,by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=E) q⟩

lemma pick_part [Nonempty J] (E : Finset J)
    (u : Fintype.card J ≤ 4*E.card) {f : J → ℝ} (p : ∀ j, 0 ≤ f j) :
    ∃ j ∈ E, f j ≤ 4 * mean f := by
  have z : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have e : E.Nonempty := Finset.card_pos.mp (by have := Fintype.card_pos (α:=J); omega)
  obtain ⟨j,b,h⟩ := pick_low e f
  have q : (Fintype.card J : ℝ) ≤ 4*(E.card : ℝ) := by exact_mod_cast u
  have l := sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun i _ _ => p i)
  refine ⟨j,b,?_⟩
  rw [mean,← mul_div_assoc,le_div_iff₀ z]
  linarith only [mul_le_mul_of_nonneg_right q (p j),h,l]

lemma pick_pair [Nonempty J] (E F : Finset J)
    (u : Fintype.card J ≤ 4*E.card) (v : Fintype.card J ≤ 4*F.card)
    {f : J → J → ℝ} (p : ∀ i j, 0 ≤ f i j) :
    ∃ i ∈ E, ∃ j ∈ F, f i j ≤ 16 * mean (fun i => mean (f i)) := by
  obtain ⟨i,h,q⟩ := pick_part E u (fun i => mean_nonneg (p i))
  obtain ⟨j,b,y⟩ := pick_part F v (p i)
  exact ⟨i,h,j,b,by linarith only [q,y]⟩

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
