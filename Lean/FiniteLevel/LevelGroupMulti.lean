import LevelGroupWord
/-!
# A norm-one coordinate product in each homogeneous degree
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Group
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
variable (T : Words ι α) (c : α → ℂ)
def axis (a : α) (j : Fin (T.d a)) : Vec ι →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (T.color a j) : Cut.Space →L[ℂ] ℂ).comp
    (ContinuousLinearMap.proj (T.loc a j))

def multi (a : α) {n : ℕ} (h : T.d a = n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Vec ι) ℂ :=
  c a • (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun j => axis T a (Fin.cast h.symm j))

lemma multi_le (a : α) {n : ℕ} (h : T.d a = n) : ‖multi T c a h‖ ≤ ‖c a‖ := by
  subst n
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro X
  change ‖c a * ∏ i, X i (T.loc a i) (T.color a i)‖ ≤ _
  rw [norm_mul,norm_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun j _ => coord T a j (X j))) (norm_nonneg _)

omit [Fintype ι] in
lemma diagonal (a : α) {n : ℕ} (h : T.d a = n) (Y : Vec ι) :
    multi T c a h (fun _ => Y) = term T c Y a := by
  subst n
  rfl

#print axioms multi_le
#print axioms diagonal

end Group

end YMCS.Level.PureGuard
