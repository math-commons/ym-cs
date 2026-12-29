import CloverShellSmooth
/-! Sum over all translations of a local insertion without moving the spin seam in the weight. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}

def push (v : Site N) (f : Field N → ℂ) := fun U => f (slide v U)
def orbitSum (f : Field N → ℂ) := fun U => ∑ v : Site N, push v f U

lemma push_cont (v : Site N) (b : Continuous f) : Continuous (push v f) :=
  b.comp (continuous_pi fun _ => continuous_apply _)

lemma orbit_cont (b : Continuous f) : Continuous (orbitSum f) :=
  continuous_finsetSum _ fun v _ => push_cont v b

lemma push_avg (β : ℝ) (k : ℤ) (v : Site N) (b : Continuous f) :
    expectation β k (push v f) = expectation β k f :=
  (same_expectation (slide_law v) (fun U => density_slide v U β k) f b).symm

theorem orbit_avg (β : ℝ) (k : ℤ) (b : Continuous f) :
    expectation β k (orbitSum f) = (Fintype.card (Site N):ℂ) * expectation β k f := by
  unfold orbitSum
  rw [← LinkRP.sum_mean β k (fun v => push v f) (fun v => push_cont v b)]
  simp only [push_avg _ _ _ b,sum_const,card_univ,nsmul_eq_mul]

lemma push_twice (u v : Site N) (f : Field N → ℂ) :
    push v (push u f) = push (u+v) f := by
  funext U
  apply congrArg f
  funext z
  change U (z.1 + u + v,z.2) = U (z.1+(u+v),z.2)
  rw [add_assoc]

lemma orbit_invariant (f : Field N → ℂ) (v : Site N) (U : Field N) :
    orbitSum f (slide v U) = orbitSum f U := by
  refine Fintype.sum_equiv (addr v) _ _ fun u => ?_
  exact congrFun (push_twice u v f) U

end YMCS.Marked.Shell
end
