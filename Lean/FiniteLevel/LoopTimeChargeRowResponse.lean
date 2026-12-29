import LoopTimeChargeSpinDates
/-!
# Single angular current for any spatial winding with spin spectators
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}


def rowResponse (β : ℝ) (k m : ℕ) (w : SpinDates N) :=
  spinCurrent (spatial_count N) (onAxis N 0) β k m (rotateDates w)

theorem row_screening (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ)
    {w : SpinDates N} (z : ∀ a ∈ w, a.1 ≠ 0) :
    |m * (expectation β k (fun U => reading (Spatial.winding N 1) 0 (wilsonPoly m) U *
      spatialRow w U)).re + rowResponse β k m w| ≤
      Real.exp 4 / Real.sqrt ((N 1).val/β) := by
  have a : ∀ y ∈ rotateDates w, y.1 ≠ onAxis N 0 := by
    intro y h
    obtain ⟨r,u,rfl⟩ := List.mem_map.mp h
    exact fun e => z r u (congrArg Prod.fst e)
  have b : ∀ y ∈ rotateDates w, y.1.2 = (onAxis N 0).2 := by
    intro y h
    obtain ⟨r,u,rfl⟩ := List.mem_map.mp h
    rfl
  let e := spatial_count N
  have q := spinValue_screen e _ (fun i => d (cycle i)) p k m _ a b
  have v : (((N 1).val-1:ℕ):ℝ)+1 = ((N 1).val:ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ (N 1).val from (N 1).pos))
  have y : Continuous (fun U => observable e (onAxis N 0) m U * spinValue e (rotateDates w) U) :=
    (obs_cont e (onAxis N 0) m).mul (spinValue_cont e (rotateDates w))
  rw [v,cyclic_mean (N:=N) β k y] at q
  simp only [rotate_dates,observable_wind,matched] at q
  exact q

end Charge

#print axioms Charge.row_screening

end YMCS.Torus.WilsonLoop.Time
