import LevelSourceLocal
/-!
# The bilinear pairing of the complex Gaussian and its dual coordinates
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
def axis (i : ι) (j : Axis) : Vec ι := fun k d => if i = k ∧ j = d then 1 else 0

lemma unit (i : ι) (j : Axis) : ‖axis i j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun d => ?_
  unfold axis
  split <;> simp

lemma away {i : ι} (j : Axis) {S : Finset ι} (h : i ∉ S) : mask S (axis i j) = 0 := by
  funext k
  rw [support]
  split
  · next hk =>
    have t : i ≠ k := fun e => h (e.symm ▸ hk)
    funext d
    simp [axis,t]
  · rfl

lemma basis (Y : Vec ι) : ∑ i, ∑ j, Y i j • axis i j = Y := by
  funext k d
  simp [Finset.sum_apply,axis,ite_and]

def dual (L : Vec ι →L[ℂ] ℂ) : Vec ι := fun i j => L (axis i j)

lemma duality (L : Vec ι →L[ℂ] ℂ) (Y : Vec ι) :
    field (dual L) Y = L Y := by
  conv => rhs; rw [← basis Y]
  simp only [field,dual,Cut.dot,map_sum,map_smul,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

#print axioms unit
#print axioms away
#print axioms duality

end Source

end YMCS.Level.PureGuard
