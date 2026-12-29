import StripCutWordBandEventL2WilsonDispMoveCouple
/-! Any prescribed length between half and three halves of the radius arises from a large matching of opposite staples. -/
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

variable {μ₀ : Measure (Links N)} [IsFiniteMeasure μ₀] {E : Finset (Plane.Edge N)}

lemma card_match (r : ℕ) : Fintype.card (Options r) ≤ 4*Fintype.card (Fin (r/2+1)) := by
  simp only [Options,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

theorem paired (e : Plane.Edge N) (l : r ≤ 2*d) (u : 2*d ≤ 3*r) :
    ∃ i j : Fin (r+1), j.val+i.val = d ∧
      (∫ X, deficit r e (i,true) (j,false) X ∂μ₀) ≤ 16 * ∫ X, cost r e X ∂μ₀ := by
  let a (i : Fin (r/2+1)) : Options r := (⟨d-r+i.val,by omega⟩,true)
  let b (i : Fin (r/2+1)) : Options r := (⟨d-(d-r+i.val),by omega⟩,false)
  have sa : Function.Injective a := by
    intro i j h
    have y := congrArg (fun k : Options r => k.1.val) h
    change d-r+i.val = d-r+j.val at y
    exact Fin.ext (by omega)
  have sb : Function.Injective b := by
    intro i j h
    have y := congrArg (fun k : Options r => k.1.val) h
    change d-(d-r+i.val) = d-(d-r+j.val) at y
    exact Fin.ext (by omega)
  obtain ⟨i,q⟩ := coupled (μ₀:=μ₀) sa sb (card_match r) e
  exact ⟨(a i).1,(b i).1,by dsimp [a,b]; omega,q⟩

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
