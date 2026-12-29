import LoopTimeChargeRowMatch
/-!
# No distance or cardinality losses for arbitrary other dates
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

theorem marked_ceiling (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ)
    {s : Stamp N} {w : List (Stamp N)} (a : s ∉ w) (l : 2*k ≤ m) (b : (m:ℝ)-2*k ≤ 8*β) :
    let z := marked β k (Spatial.winding N 1) s (wilsonPoly m) w
    0 ≤ z ∧ ‖z‖ ≤ Real.exp (-((m:ℝ)-2*k)^2/16 * ((N 1).val/β)) := by
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero ((N ∘ cycle) 2).pos.ne'
  dsimp only
  rw [marked_mean _ _ _ e]
  have r : onAxis N s ∉ w.map (onAxis N) := by
    intro y
    obtain ⟨x,u,v⟩ := List.mem_map.mp y
    exact a ((show x = s from congrArg Prod.fst v) ▸ u)
  have h : ∀ y ∈ w.map (onAxis N), y.2 = (onAxis N s).2 := by
    intro y z
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp z
    rfl
  rw [← rowValue_mean e _ _ _ _ _ r h]
  have q := (rowTest _ _ m r h).exponential e (fun i => d (cycle i)) p k l b
  have g : ((N 1).val:ℝ) = n+1 := by exact_mod_cast (show (N 1).val = n+1 from e)
  rw [g]
  exact q

end Charge

#print axioms Charge.marked_ceiling

end YMCS.Torus.WilsonLoop.Time
