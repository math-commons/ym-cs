import ReadEdges

/-!
# An explicit error bound for the infinite-volume clover product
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

def charge (J : ℝ) := 4/3*fee J

lemma fee_nn (h : 1 ≤ J) : 0 ≤ fee J := by
  have v := zero_le_one.trans h
  unfold fee
  positivity

theorem cascade (f : Replicas.Profile l Z₀) (h : Valid P) (k : ℕ)
    (u : Start Z₀ d n J ε) (q : Room P n) (p : 0 ≤ H) (v : Full l P n n n H) :
    dist (view l P (2^k*n) (2^k*n) (2^k*n)) (view l P n n n) ≤ charge J * H * ε := by
  induction k generalizing n ε H with
  | zero =>
    have := fee_nn u.growth
    have := u.nn
    simp only [pow_zero,one_mul,dist_self,charge]
    positivity
  | succ k ih =>
    have i := u.nn
    have j : 0 ≤ J := zero_le_one.trans u.growth
    have e := fee_nn u.growth
    obtain ⟨a,b⟩ := triple u f h q p v
    have m := ih u.next (q.mono (by omega)) (by positivity) a
    rw [pow_succ,mul_assoc]
    refine (dist_triangle _ (view l P (2*n) (2*n) (2*n)) _).trans ((add_le_add m b).trans ?_)
    unfold charge
    linarith only [mul_le_mul_of_nonneg_right u.gain
      (show 0 ≤ fee J * H * ε by positivity)]

theorem estimate (f : Replicas.Profile l Z₀) (h : Valid P)
    (s : Scalar l r) (u : Start Z₀ d n J ε) (q : Room P n) (p : 0 ≤ H)
    (v : Full l P n n n H) : dist (plane l P) (view l P n n n) ≤ charge J * H * ε := by
  obtain ⟨μ,_,g⟩ := infinite_words s
  have y : Tendsto (fun k : ℕ => 2^k*n) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right _ u.size)
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide))
  exact le_of_tendsto (((g _ h).1.comp y).dist tendsto_const_nhds)
    (Eventually.of_forall fun k => cascade f h k u q p v)

#print axioms fee_nn
#print axioms cascade
#print axioms estimate

end YMCS.Marked.InfiniteBox.FiniteRead
