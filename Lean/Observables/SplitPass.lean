import SplitSignal
import SplitMesh

/-!
# A common mesh for the six initial measurements with splitting
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}
variable {μ z : ℝ}

open YMCS.Five.Exterior.Slab.Band

def SplitPass (l d n : ℕ) (J ε : ℝ) :=
  ∃ (x : StateWord) (H K γ : ℝ), let A := placedPair x x
    let B := placedPair (advance x 1) x
    Room A n ∧ Room B n ∧ 0 ≤ H ∧ 0 ≤ K ∧ 0 < γ ∧
    ∃ᶠ w in BoxControl.fine,
      countOn l d n (2*n) (2*n) w ≤ ε^2 ∧
      ‖observation l A n n n univ w‖ + γ ≤ H^8 ∧
      ‖observation l B n n n univ w‖ + γ ≤ K^8 ∧
      splitCharge J*(H+K)*ε + γ ≤
        dist (observation l A n n n {base} w) (observation l B n n n {base} w)

theorem SplitPass.limit (f : Replicas.Profile l Z₀) (v : SplitPass l d n J ε) :
    mainCost (Stress.rect Z₀) d (unitSize n) ≤ ε^2 ∧ SplitSignal l n J ε := by
  obtain ⟨x,H,K,γ,h,k,a,b,y,w⟩ := v
  have g := validPair x x
  have i := validPair (advance x 1) x
  have u := le_of_tendsto_of_frequently ((octet_limit l g h).norm.add_const γ)
    (w.mono fun _ z => z.2.1)
  have t := le_of_tendsto_of_frequently ((octet_limit l i k).norm.add_const γ)
    (w.mono fun _ z => z.2.2.1)
  have e := ge_of_tendsto_of_frequently
    ((view_limit l (inside g h h h) h.1 h.1 h.1).dist
      (view_limit l (inside i k k k) k.1 k.1 k.1)) (w.mono fun _ z => z.2.2.2)
  have p : 0 < 2*n := by have := h.1;omega
  have v := le_of_tendsto_of_frequently (count_limit f d h.1 p p) (w.mono fun _ z => z.1)
  rw [size_double] at v
  exact ⟨v,
    x,H,K,⟨h,a,lt_of_lt_of_le (lt_add_of_pos_right _ y) u⟩,
      ⟨k,b,lt_of_lt_of_le (lt_add_of_pos_right _ y) t⟩,
      lt_of_lt_of_le (lt_add_of_pos_right _ y) e⟩

#print axioms SplitPass.limit

end YMCS.Marked.InfiniteBox.FiniteRead
