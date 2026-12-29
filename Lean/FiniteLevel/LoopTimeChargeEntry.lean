import LoopTimeChargeCopies
/-!
# Positive-type colour probes and bounded winding pair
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {S : Type}

def entry (x : S) (g : S → SU) := (g x).val 0 0

lemma entry_pos (x : S) : PositiveType (entry x) := by
  refine ⟨Color,inferInstance,fun i g => (g x).val 0 i,
    fun _ => (continuous_apply _).subtype_val.matrix_elem _ _,?_⟩
  intro a b
  change ((b x).val * (a x).valᴴ) 0 0 = _
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  rw [conjTranspose_apply,Complex.star_def,mul_comm]

lemma entry_bound (x : S) (g : S → SU) : ‖entry x g‖ ≤ 1 :=
  entry_le (g x).property _ _

def chargedPair (x y : S) (m : ℕ) (g : S → SU) := entry x g ^ m * conj (entry y g ^ m)

lemma pair_pos (x y : S) (m : ℕ) : PositiveType (chargedPair x y m) :=
  ((entry_pos x).pow m).mul ((PositiveType.pow (entry_pos y) m).conjugate)

lemma pair_bound (x y : S) (m : ℕ) (g : S → SU) : ‖chargedPair x y m g‖ ≤ 1 := by
  rw [chargedPair,norm_mul,RCLike.norm_conj,norm_pow,norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (entry_bound x g)) (by positivity)
    (pow_le_one₀ (norm_nonneg _) (entry_bound y g))

end Charge

#print axioms Charge.entry_pos
#print axioms Charge.entry_bound
#print axioms Charge.pair_pos
#print axioms Charge.pair_bound

end YMCS.Torus.WilsonLoop.Time
