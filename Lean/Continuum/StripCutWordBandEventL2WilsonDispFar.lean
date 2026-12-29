import StripCutWordBandEventL2WilsonDispPigeon
/-! Each orientation with at least half of the available staple length occupies at least one quarter of the actual choice distribution. -/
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

def high (r : ℕ) (b : Bool) (i : Fin (r/2+1)) : Options r :=
  (⟨r-i.val,by omega⟩,b)

def far (r : ℕ) (b : Bool) := Finset.univ.image (high r b)

lemma high_inj (r : ℕ) (b : Bool) : Function.Injective (high r b) := by
  intro i j h
  have q := congrArg (fun v : Options r => v.1.val) h
  change r-i.val = r-j.val at q
  apply Fin.ext
  omega

lemma far_card (r : ℕ) (b : Bool) : Fintype.card (Options r) ≤ 4 * (far r b).card := by
  rw [far,card_image_of_injective _ (high_inj r b),card_univ]
  simp only [Options,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

lemma far_spec {b : Bool} {j : Options r} (h : j ∈ far r b) :
    j.2 = b ∧ r ≤ 2*j.1.val := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨rfl,show r ≤ 2*(r-i.val) by omega⟩

theorem far_pick (f : Options r → Options r → ℝ) (p : ∀ i j, 0 ≤ f i j) :
    ∃ i j : Fin (r+1), r ≤ 2*i.val ∧ r ≤ 2*j.val ∧
    f (i,true) (j,false) ≤ 16 * mean (fun i => mean (f i)) := by
  obtain ⟨i,h,j,b,q⟩ := pick_pair _ _ (far_card r true) (far_card r false) p
  refine ⟨i.1,j.1,(far_spec h).2,(far_spec b).2,?_⟩
  rw [← (far_spec h).1,← (far_spec b).1]
  exact q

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
