import LoopStepRectangleDelta
/-!
# Comparison of an even unit difference with an even difference on a coarse mesh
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

namespace Step
open Reference Vacuum.Forest

namespace Creutz

variable {n r q m : ℕ} {a u v : ℝ}

lemma atom (c : 0 ≤ a) (p : 0 ≤ u) (w : 0 ≤ v) (e : r+(q+1)*(2*m) ≤ n) :
    ((q:ℝ)+1)^(2*m) * (a * u^(r+q*m) * v^(n-(r+q*m+1*(2*m))) *
      (u^1-v^1)^(2*m)) ≤
    a * u^r * v^(n-(r+(q+1)*(2*m))) * (u^(q+1)-v^(q+1))^(2*m) := by
  have f : n-(r+q*m+1*(2*m)) = n-(r+(q+1)*(2*m))+q*m := by
    rw [Nat.add_mul,one_mul,show q*(2*m)=q*m*2 by ring] at e ⊢
    omega
  have b := pow_le_pow_left₀ (by positivity) (pair_even p w q) m
  have g := mul_le_mul_of_nonneg_left b (show 0 ≤ a*u^r*v^(n-(r+(q+1)*(2*m))) by positivity)
  rw [f,pow_add,pow_add,pow_one,pow_one]
  simp only [pow_mul,mul_pow] at g ⊢
  exact le_trans (le_of_eq (by ring)) g

lemma mesh (D : Beam.Table n) (e : r+(q+1)*(2*m) ≤ n) :
    ((q:ℝ)+1)^(2*m) * diff 1 D.sum (2*m) (r+q*m) ≤ diff (q+1) D.sum (2*m) r := by
  have b : r+q*m+1*(2*m) ≤ n := by
    rw [Nat.add_mul,one_mul,show q*(2*m)=q*m*2 by ring] at e
    omega
  rw [table_diff D b,table_diff D e,Finset.mul_sum]
  exact sum_le_sum fun i _ => atom (D.pos i) (D.left i) (D.right i) e

lemma even_nonneg (D : Beam.Table n) (e : r+q*(2*m) ≤ n) :
    0 ≤ diff q D.sum (2*m) r := by
  rw [table_diff D e]
  exact sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (mul_nonneg (D.pos i) (pow_nonneg (D.left i) _)) (pow_nonneg (D.right i) _))
    (Even.pow_nonneg (even_two_mul m) _)

end Creutz

end Step

#print axioms Step.Creutz.atom
#print axioms Step.Creutz.mesh
#print axioms Step.Creutz.even_nonneg

end YMCS.Torus.WilsonLoop.Time
