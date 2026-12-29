import LoopTimeChargeReading
import LoopTimeChargeSharp
import LoopTimeChargeContact
/-!
# Spatial winding bounds on the original temporal circle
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

variable {n k m : ℕ} {β : ℝ}

variable (d : EvenBox N) (p : 1 ≤ β)
include d p

theorem winding_floor (k m : ℕ) (s : Stamp N) :
    1/((m:ℝ)+1)^2 ≤
      (moment β k (Spatial.winding N 1) s s (wilsonPoly m) (wilsonPoly m)).re := by
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero ((N ∘ cycle) 2).pos.ne'
  rw [rotated e]
  exact sharp e _ (fun i => d (cycle i)) p k m

theorem winding_ceiling (k m : ℕ)
    {s t : Stamp N} (a : s ≠ t) (l : 2*k ≤ m) (b : (m:ℝ)-2*k ≤ 8*β) :
    let z := moment β k (Spatial.winding N 1) s t (wilsonPoly m) (wilsonPoly m)
    0 ≤ z ∧ ‖z‖ ≤ Real.exp (-((m:ℝ)-2*k)^2/16 * ((N 1).val/β)) := by
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero ((N ∘ cycle) 2).pos.ne'
  dsimp only
  rw [rotated e]
  have h : onAxis N t ≠ onAxis N s := fun h => a (congrArg Prod.fst h.symm)
  have q := separated_time e (fun i => d (cycle i)) p k m h rfl l b
  have g : ((N 1).val:ℝ) = n+1 := by exact_mod_cast (show (N 1).val = n+1 from e)
  rw [g]
  exact q

end Charge

#print axioms Charge.winding_floor
#print axioms Charge.winding_ceiling

end YMCS.Torus.WilsonLoop.Time
