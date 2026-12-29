import StripCutWordBandEventL2WilsonDispBounds
/-! A path may use the selected base edge just once in either direction. Multiplying by paths avoiding that edge preserves this property. -/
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

open Function
variable [DecidableEq I] {e : I} {L K : (I → SU) → SU}

def Avoids (L : (I → SU) → SU) (e : I) : Prop :=
  ∀ X v, L (update X e v) = L X

def Once (L : (I → SU) → SU) (e : I) : Prop :=
  ∀ X, ∃ A B : SU, (∀ v, L (update X e v) = A * v * B) ∨
    (∀ v, L (update X e v) = A * v⁻¹ * B)

lemma Avoids.mul (a : Avoids L e) (b : Avoids K e) :
    Avoids (fun X => L X * K X) e := fun X v => congrArg₂ (· * ·) (a X v) (b X v)

lemma Avoids.inv (a : Avoids L e) : Avoids (fun X => (L X)⁻¹) e :=
  fun X v => congrArg Inv.inv (a X v)

lemma Once.right (a : Once L e) (b : Avoids K e) :
    Once (fun X => L X * K X) e := by
  intro X
  obtain ⟨A,B,h⟩ := a X
  refine ⟨A,B*K X,?_⟩
  rcases h with h|h
  · left; intro v; simp only [h,b X v,mul_assoc]
  · right; intro v; simp only [h,b X v,mul_assoc]

lemma Once.left (a : Once L e) (b : Avoids K e) :
    Once (fun X => K X * L X) e := by
  intro X
  obtain ⟨A,B,h⟩ := a X
  refine ⟨K X*A,B,?_⟩
  rcases h with h|h
  · left; intro v; simp only [h,b X v,mul_assoc]
  · right; intro v; simp only [h,b X v,mul_assoc]

lemma Once.inv (a : Once L e) : Once (fun X => (L X)⁻¹) e := by
  intro X
  obtain ⟨A,B,h⟩ := a X
  refine ⟨B⁻¹,A⁻¹,?_⟩
  rcases h with h|h
  · right; intro v; simp only [h,mul_inv_rev,mul_assoc]
  · left; intro v; simp only [h,mul_inv_rev,inv_inv,mul_assoc]

lemma edge (e : I) : Once (fun X => X e) e :=
  fun X => ⟨1,1,Or.inl fun v => by simp⟩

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
