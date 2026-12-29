import CloverShellTwice
import CloverShellFootprint
import CloverShellSpend
/-! The same translation gain holds for one bare clover and any shifted product, with a cost linear in the number of marks. -/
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

def printSet (x : Fin n → Site N) := univ.biUnion fun i => footprint (x i)

lemma print_size (x : Fin n → Site N) : (printSet x).card ≤ n*343 := by
  refine card_biUnion_le.trans ((sum_le_sum fun j _ => footprint_size (x j)).trans ?_)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]

lemma confined_shift (w : Wide N) (β : ℝ) (p : Fin n → Label) (x : Fin n → Site N)
    (d : Fin n → ℂ) : confined (printSet x) (shifted β p x d) := by
  intro v h U V
  refine prod_congr rfl fun i _ => ?_
  have e : v ∉ footprint (x i) := fun z => h (mem_biUnion.mpr ⟨i,mem_univ i,z⟩)
  exact congrArg (· - d i) (confined_Y w β (x i) (p i) v e U V)

theorem mark_saving (g : 0 < β) (k : ℤ) (w : Wide N) (t : FaceControl N β 0 C) (v : 0 ≤ B)
    (hn : 1 ≤ n) (x : Fin n → Site N) (p : Fin n → Label) (d : Fin n → ℂ) (b : ∀ i, ‖d i‖ ≤ B)
    (y : Site N) :
    Fintype.card (Site N) * ‖residual y β k (shifted β p x d)‖^2 ≤
      (ratio N β k ^ 2 - 1) * (((n*343:ℕ):ℝ)+16) * momentBound 1 B C (n+n) := by
  rw [mul_assoc (ratio N β k ^ 2 - 1)]
  refine (local_saving g.le k y (shifted_cont _ _ _ _) (confined_shift w β p x d)
    (print_size x)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (double_cost g t v hn p x d b)
    (by positivity)) (variance_price g.le k N)

theorem single_saving (g : 0 < β) (k : ℤ) (w : Wide N) (t : FaceControl N β 0 C)
    (x y : Site N) (p : Label) :
    Fintype.card (Site N) * ‖residual y β k (fun U => Y β U x p)‖^2 ≤
      (ratio N β k ^ 2 - 1) * (359 * momentBound 1 0 C 2) := by
  refine (local_saving g.le k y (Y_continuous _ _ _) (confined_Y w β x p)
    (footprint_size x)).trans ?_
  norm_num
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cost_Y g t x p)
    (by norm_num)) (variance_price g.le k N)

end YMCS.Marked.Shell
end
