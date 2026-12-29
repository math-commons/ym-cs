import SplitStep

/-!
# The marked edge comparison on all three shapes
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

lemma stair_edge (u : Stair (Stress.rect Z₀) d (unitSize n) J ε) (v : Trace (Stress.rect Z₀))
    (i : 0 < a) (j : 0 < b)
    (g : Band.cost (Stress.rect Z₀) d (unitSize n) (length a) (length b) ≤ 5*ε^2)
    (z : -(5/2)*ε^2 ≤ Band.cost (Stress.rect Z₀) d (2*unitSize n) (length a) (length b)) :
    Edge Z₀ n a b J (15/4*ε) := by
  have h := BoxControl.positive i
  have f := BoxControl.positive j
  have y := count_anti v u.pos h f (show unitSize n ≤ 2*unitSize n by linarith [u.pos]) d
  constructor
  · rw [bill_eq,len_half]
    exact (small_pad u.rank (y.trans g) u.tiny).trans_le u.overhead
  rw [price_eq,len_half]
  exact (sixth_price v u.rank u.pos h f g z u.tiny (sq_nonneg _)).trans_eq (by ring)

theorem stair_edges (u : Stair (Stress.rect Z₀) d (unitSize n) J ε) (v : Trace (Stress.rect Z₀))
    (p : 0 < n) :
    Edge Z₀ n n n J (15/4*ε) ∧ Edge Z₀ n n (2*n) J (15/4*ε) ∧
    Edge Z₀ n (2*n) (2*n) J (15/4*ε) := by
  have i : 0 < 2*n := by omega
  obtain ⟨a,b,c⟩ := u.lower v
  obtain ⟨w,y,_⟩ := u.upper v
  refine ⟨stair_edge u v p p ?_ ?_,stair_edge u v p i ?_ ?_,stair_edge u v i i ?_ ?_⟩
  · rw [len_half]; exact u.seed.trans (by linarith [sq_nonneg ε])
  · rw [len_half]; exact a
  · rw [len_double,len_half]; exact w
  · rw [len_double,len_half]; exact b
  · rw [len_double,len_half]; exact y
  rw [len_double,len_half]; exact c

#print axioms stair_edge
#print axioms stair_edges

end YMCS.Marked.InfiniteBox.FiniteRead
