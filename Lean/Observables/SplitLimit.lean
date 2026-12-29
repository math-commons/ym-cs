import SplitTriple

/-!
# A convergent bound for the drift of each marked expectation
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

def splitCharge (J : ℝ) := 4/3*splitFee J

lemma split_fee_nn (h : 1 ≤ J) : 0 ≤ splitFee J := by
  have v := zero_le_one.trans h
  unfold splitFee
  positivity

theorem split_cascade (f : Replicas.Profile l Z₀) (h : Valid P) (k : ℕ)
    (t : Trace (Stress.rect Z₀)) (u : Stair (Stress.rect Z₀) d (unitSize n) J ε) (q : Room P n) (p : 0 ≤ H) (v : Full l P n n n H) :
    dist (view l P (2^k*n) (2^k*n) (2^k*n)) (view l P n n n) ≤ splitCharge J * H * ε := by
  induction k generalizing n ε H with
  | zero =>
    have := split_fee_nn u.growth
    have := u.budget.le
    simp only [pow_zero,one_mul,dist_self,splitCharge]
    positivity
  | succ k ih =>
    have i := u.budget.le
    have j : 0 ≤ J := zero_le_one.trans u.growth
    have e := split_fee_nn u.growth
    obtain ⟨a,b⟩ := split_triple u t f h q p v
    have y : Stair (Stress.rect Z₀) d (unitSize (2*n)) J (ε/(4*J^3)) := by
      rw [size_double]
      exact u.next t
    have m := ih y (q.mono (by omega)) (by positivity) a
    rw [pow_succ,mul_assoc]
    refine (dist_triangle _ (view l P (2*n) (2*n) (2*n)) _).trans ((add_le_add m b).trans ?_)
    unfold splitCharge
    have l : 0 < J := zero_lt_one.trans_le u.growth
    exact le_of_eq (by field_simp;ring)

theorem split_estimate (f : Replicas.Profile l Z₀) (h : Valid P)
    (s : Scalar l r) (t : Trace (Stress.rect Z₀)) (u : Stair (Stress.rect Z₀) d (unitSize n) J ε) (q : Room P n) (p : 0 ≤ H)
    (v : Full l P n n n H) : dist (plane l P) (view l P n n n) ≤ splitCharge J * H * ε := by
  obtain ⟨μ,_,g⟩ := infinite_words s
  have y : Tendsto (fun k : ℕ => 2^k*n) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right _ q.1)
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide))
  exact le_of_tendsto (((g _ h).1.comp y).dist tendsto_const_nhds)
    (Eventually.of_forall fun k => split_cascade f h k t u q p v)

#print axioms split_fee_nn
#print axioms split_cascade
#print axioms split_estimate

end YMCS.Marked.InfiniteBox.FiniteRead
