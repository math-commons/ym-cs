import ReadPrice

/-!
# Add the three slabs in cyclic order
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

theorem three_costs (u : Start Z₀ d n J ε) :
    Edge Z₀ n n n J ε ∧ Edge Z₀ n n (2*n) J (2*ε) ∧
      Edge Z₀ n (2*n) (2*n) J (4*ε) := by
  have a := u.size
  have m : 0 < 2*n := by omega
  have v := widen_once u.trace u.pos
  change _ ≤ YMCS.Five.Exterior.Slab.stretch (defect (reduced (Stress.rect Z₀) d) (unitSize n)) at v
  have w := widen_square u.trace u.pos (u.start.trans (by linarith only [u.small]))
  have s := w.trans (twice_linear (u.start.trans (by linarith only [u.small])))
  unfold YMCS.Five.Exterior.Slab.stretch at v
  refine ⟨cost_edge u a a ?_ (by linarith only [u.small]),
    cost_edge u a m ?_ (by linarith only [u.small]),
    cost_edge u m m ?_ (by linarith only [u.small])⟩
  · rw [len_half];exact u.start
  · rw [len_double,len_half]
    linarith only [v,u.start,sq_nonneg (defect (reduced (Stress.rect Z₀) d) (unitSize n))]
  rw [len_double,len_half]
  linarith only [s,u.start,sq_nonneg (defect (reduced (Stress.rect Z₀) d) (unitSize n))]

lemma Edge.step (e : Edge Z₀ n a b J δ) (f : Replicas.Profile l Z₀) (h : Valid P)
    (A : Room P a) (B : Room P b) (q : Room P n) (p : 0 ≤ H) (g : 0 ≤ δ)
    (v : Full l P a b n H) :
    Full l P a b (2*n) (J*H) ∧
      dist (view l P a b (2*n)) (view l P a b n) ≤ H*(4/5*δ) := by
  have t := q.1
  have m : n < 2*n := by omega
  refine ⟨v.grow q m (((toll_limit f A.1 B.1 t m).eventually
    (gt_mem_nhds e.pad)).mono fun _ w => w.le),?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (v.comparison f h A B q m.le p).trans
    (mul_le_mul_of_nonneg_left e.price (sq_nonneg _))

def fee (J : ℝ) := (4/5)*(1+2*J+4*J^2)

theorem triple (u : Start Z₀ d n J ε) (f : Replicas.Profile l Z₀) (h : Valid P)
    (q : Room P n) (p : 0 ≤ H) (v : Full l P n n n H) :
    Full l P (2*n) (2*n) (2*n) (J^3*H) ∧
      dist (view l P (2*n) (2*n) (2*n)) (view l P n n n) ≤ fee J * H * ε := by
  obtain ⟨x,y,z⟩ := three_costs u
  have i := u.nn
  have j : 0 ≤ J := zero_le_one.trans u.growth
  have t : Room P (2*n) := q.mono (by omega)
  obtain ⟨b,w⟩ := x.step f h.spin_valid q.spin_room q.spin_room q.spin_room p i v.cycle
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
      (add_le_add k w))).trans_eq (by unfold fee;ring))⟩

#print axioms three_costs
#print axioms Edge.step
#print axioms triple

end YMCS.Marked.InfiniteBox.FiniteRead
