import LoopStepRectangleScalar
/-!
# Forward differences of both positive and centered lattice profiles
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

def diff (h : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, r => f r
  | m+1, r => diff h f m (r+h) - diff h f m r

variable {m r h n : ℕ} {f : ℕ → ℝ}

lemma diff_bound {K : ℝ} (p : ∀ s, r ≤ s → s ≤ r+h*m → |f s| ≤ K) :
    |diff h f m r| ≤ 2^m*K := by
  induction m generalizing r with
  | zero => simpa [diff] using p r le_rfl (by omega)
  | succ m ih =>
    rw [Nat.mul_succ] at p
    rw [diff,pow_succ]
    exact (abs_sub _ _).trans (by
      linarith only [ih (r:=r+h) (fun s a b => p s (by omega) (by omega)),
        ih (r:=r) (fun s a b => p s a (by omega))])

lemma table_diff (D : Beam.Table n) (e : r+h*m ≤ n) :
    diff h D.sum m r = ∑ i, D.c i * D.u i ^ r * D.v i ^ (n-(r+h*m)) *
      (D.u i ^ h - D.v i ^ h)^m := by
  induction m generalizing r with
  | zero => simp [diff,Beam.Table.sum]
  | succ m ih =>
    rw [Nat.mul_succ] at e
    rw [diff,ih (by omega),ih (by omega),← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Nat.mul_succ,show r+h+h*m = r+(h*m+h) by omega,
      show n-(r+h*m)=n-(r+(h*m+h))+h by omega,pow_add _ _ h,pow_add _ _ h,
      pow_succ (_-_)]
    ring

end Creutz

end Step

#print axioms Step.Creutz.diff_bound
#print axioms Step.Creutz.table_diff

end YMCS.Torus.WilsonLoop.Time
