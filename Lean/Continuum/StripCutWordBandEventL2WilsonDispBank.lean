import StripCutWordBandEventL2WilsonDispProduct
/-! Each staple bank uses one coordinate of the original choice array. Its dispersion is a continuous gauge-invariant local observable. -/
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
open Rectangle
variable {x : Plane.Base N} {e : Plane.Edge N}

abbrev Options (r : ℕ) := Fin (r+1) × Bool

def bank (r : ℕ) (X : Links N) (e : Plane.Edge N) (j : Options r) :=
  detour X e.1 e.2 j.1.val j.2

def cost (r : ℕ) (e : Plane.Edge N) (X : Links N) := loss (bank r X e)

def total (r : ℕ) (E : Finset (Plane.Edge N)) (X : Links N) :=
  ∑ e ∈ E, cost r e X

lemma select_bank (X : Links N) (s : Choices N r) :
    select (bank r X) s = Rectangle.modify s X := rfl

lemma bank_cont (r : ℕ) (e : Plane.Edge N) (j : Options r) :
    Continuous fun X => bank r X e j :=
  (continuous_apply e).comp (modify_cont (N:=N) (r:=r) (fun _ => j))

lemma cost_cont (r : ℕ) (e : Plane.Edge N) : Continuous (cost r e) :=
  loss_cont (U:=fun X => bank r X e) (bank_cont r e)

lemma total_cont (r : ℕ) (E : Finset (Plane.Edge N)) : Continuous (total r E) :=
  continuous_finsetSum _ fun e _ => cost_cont r e

lemma bank_spin (r : ℕ) (e : Plane.Edge N) (g : Line N) (X : Links N) :
    bank r (spin N g X) e = fun j => g (src e) * bank r X e j * (g (dst e))⁻¹ := by
  funext j
  exact congrFun (modify_gauge (r:=r) (fun _ => j) X g) e

lemma cost_spin (r : ℕ) (e : Plane.Edge N) (g : Line N) (X : Links N) :
    cost r e (spin N g X) = cost r e X := by rw [cost,bank_spin,loss_gauge,cost]

lemma cost_zero (e : Plane.Edge N) (X : Links N) : cost 0 e X = 0 := by
  have h : bank 0 X e = fun _ => X e :=
    funext fun j => congrFun (modify_zero (fun _ => j) X) e
  rw [cost,h,loss_constant]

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
