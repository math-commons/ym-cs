import SplitEdges

/-!
# All three changes in the marked cube at a split spectrum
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

def splitFee (J : ℝ) := 3*(1+J+J^2)

theorem split_triple (u : Stair (Stress.rect Z₀) d (unitSize n) J ε)
    (g : Trace (Stress.rect Z₀)) (f : Replicas.Profile l Z₀) (h : Valid P)
    (q : Room P n) (p : 0 ≤ H) (v : Full l P n n n H) :
    Full l P (2*n) (2*n) (2*n) (J^3*H) ∧
      dist (view l P (2*n) (2*n) (2*n)) (view l P n n n) ≤ splitFee J * H * ε := by
  obtain ⟨x,y,z⟩ := stair_edges u g q.1
  have i := u.budget
  have j : 0 ≤ J := zero_le_one.trans u.growth
  have t : Room P (2*n) := q.mono (by omega)
  obtain ⟨b,w⟩ := x.step f h.spin_valid q.spin_room q.spin_room q.spin_room p (by positivity) v.cycle
  obtain ⟨c,k⟩ := y.step f h.spin_valid.spin_valid q.spin_room.spin_room t.spin_room.spin_room
    q.spin_room.spin_room (by positivity) (by positivity) b.cycle
  have r := c.cycle
  rw [spin_three] at r
  obtain ⟨a,e⟩ := z.step f h t t q (by positivity) (by positivity) r
  rw [view_cycle l h t q q,view_cycle l h q q q] at w
  rw [view_cycle l h.spin_valid t.spin_room q.spin_room t.spin_room,
    view_cycle l h.spin_valid q.spin_room q.spin_room t.spin_room,
    view_cycle l h t t q, view_cycle l h t q q] at k
  rw [show J^3*H = J*(J*(J*H)) by ring]
  exact ⟨a,(dist_triangle _ (view l P (2*n) (2*n) n) _).trans
    ((add_le_add e ((dist_triangle _ (view l P (2*n) n n) _).trans
      (add_le_add k w))).trans_eq (by unfold splitFee;ring))⟩

#print axioms split_triple

end YMCS.Marked.InfiniteBox.FiniteRead
