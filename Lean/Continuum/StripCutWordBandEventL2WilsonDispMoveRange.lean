import StripCutWordBandEventL2WilsonDispMoveForward
import StripCutWordBandEventL2WilsonDispMoveOpposite
/-! A prescribed elementary strip of any integer length up to one and a half times the radius can be tested via one edge. -/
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

theorem short_pair (e : Plane.Edge N) (l : 2*d ≤ r) :
    ∃ i j : Fin (r+1), j.val+d = i.val ∧
      (∫ X, deficit r e (i,true) (j,true) X ∂μ₀) ≤ 16 * ∫ X, cost r e X ∂μ₀ := by
  let a (i : Fin (r/2+1)) : Options r := (⟨i.val+d,by omega⟩,true)
  let b (i : Fin (r/2+1)) : Options r := (⟨i.val,by omega⟩,true)
  have sa : Function.Injective a := by
    intro i j h
    have y := congrArg (fun k : Options r => k.1.val) h
    change i.val+d = j.val+d at y
    exact Fin.ext (by omega)
  have sb : Function.Injective b :=
    fun i j h => Fin.ext (congrArg (fun k : Options r => k.1.val) h)
  obtain ⟨i,q⟩ := coupled (μ₀:=μ₀) sa sb (card_match r) e
  exact ⟨(a i).1,(b i).1,rfl,q⟩

def stripCost (x : Plane.Base N) (o : Fin 2) (d : ℕ) (X : Links N) :=
  1-halfTrace (stripLoop x o d X)

theorem prescribe (e : Plane.Edge N) (u : 2*d ≤ 3*r) :
    ∃ x, (∫ X, stripCost x e.2 d X ∂μ₀) ≤ 16 * ∫ X, cost r e X ∂μ₀ := by
  by_cases l : r ≤ 2*d
  · obtain ⟨i,j,h,b⟩ := paired (μ₀:=μ₀) e l u
    refine ⟨start e.1 (across e.2) j.val,le_trans (le_of_eq ?_) b⟩
    apply integral_congr_ae
    refine .of_forall fun X => ?_
    rw [deficit_thin,h,thin_loop]
    simp only [stripCost,stripLoop]
    split <;> rfl
  obtain ⟨i,j,h,b⟩ := short_pair (μ₀:=μ₀) e (lt_of_not_ge l).le
  refine ⟨advance (across e.2) j.val e.1,le_trans (le_of_eq ?_) b⟩
  apply integral_congr_ae
  refine .of_forall fun X => ?_
  change _ = 1 - halfTrace ((detour X e.1 e.2 i.val true)⁻¹ * detour X e.1 e.2 j.val true)
  rw [← h,forward_trace,thin_loop]
  simp only [stripCost,stripLoop]
  split <;> rfl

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
