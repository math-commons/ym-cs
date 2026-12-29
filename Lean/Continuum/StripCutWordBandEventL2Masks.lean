import StripCutWordBandEventDensity
/-! Recover the expectations of every bounded mask from its values on measurable sets. -/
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

variable {F G : Mask X → ℝ} {τ : SignedMeasure X}

theorem agree (a : Represents F ν) (b : Represents G τ)
    (e : ∀ S, MeasurableSet S → ν S = τ S) (f : Mask X) :
    F f = G f := by
  obtain ⟨x,u⟩ := a.cap
  obtain ⟨y,v⟩ := b.cap
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine from_binary (L := fun h => F h - G h) (C := x+y) ?_ ?_ ?_ f
  · intro h k l p
    dsimp only
    rw [mul_sub,a.mid h k l p,b.mid h k l p]
    ring
  · exact fun h => (abs_sub _ _).trans (add_le_add (u h) (v h))
  rintro _ ⟨S,h,rfl⟩
  simp only [a.event S h,b.event S h,e S h,sub_self,abs_zero,le_refl]

def score (ρ : Measure X) (w g : X → ℝ) := ∫ x, g x * w x ∂ρ
def spread (ρ : Measure X) (g : X → ℝ) := (∫ x, g x ^ 2 ∂ρ) - (∫ x, g x ∂ρ)^2
def Controls (ρ : Measure X) (w : X → ℝ) (c : ℝ) :=
  ∀ f : Mask X, score ρ w f.f ^ 2 ≤ spread ρ f.f * c

lemma score_eq (a : Represents F ν) (b : Integrable w ρ) (e : ρ.withDensityᵥ w = ν)
    (f : Mask X) : F f = score ρ w f.f := by
  refine agree a (push_represents measurable_id b) ?_ f
  intro S h
  rw [pushed,VectorMeasure.map_apply _ measurable_id h,e]
  rfl

lemma mean_eq [IsFiniteMeasure ρ] (a : Represents F ν)
    (b : ∀ S, MeasurableSet S → ν S = ρ.real S)
    (f : Mask X) : F f = ∫ x, f.f x ∂ρ := by
  have t : Integrable (fun _ : X => (1:ℝ)) ρ := integrable_const _
  have l (S : Set X) (h : MeasurableSet S) : ν S = pushed ρ id (fun _ => 1) S := by
    rw [b S h,pushed,VectorMeasure.map_apply _ measurable_id h,Set.preimage_id,
      withDensityᵥ_apply t h,setIntegral_const,smul_eq_mul,mul_one]
  rw [agree a (push_represents measurable_id t) l]
  simp [against]

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
