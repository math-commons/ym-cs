import LoopTimeChargeCommute
/-!
# Finite sums of positive type on a compact gauge group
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

variable {G : Type} [Group G] [TopologicalSpace G]

def PositiveType (f : G → ℂ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (u : R → G → ℂ), (∀ i, Continuous (u i)) ∧
    ∀ a b, f (b * a⁻¹) = ∑ i, conj (u i a) * u i b

variable {f g : G → ℂ}

lemma PositiveType.cont (p : PositiveType f) : Continuous f := by
  obtain ⟨R,k,u,h,y⟩ := p
  have e : f = fun b => ∑ i, conj (u i 1) * u i b :=
    funext fun b => by simpa only [inv_one,mul_one] using y 1 b
  rw [e]
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (h i))

lemma PositiveType.one : PositiveType (fun _ : G => 1) :=
  ⟨Unit,inferInstance,fun _ _ => 1,fun _ => continuous_const,by simp⟩

lemma PositiveType.mul (p : PositiveType f) (q : PositiveType g) :
    PositiveType (fun x => f x * g x) := by
  obtain ⟨R,k,u,h,y⟩ := p
  obtain ⟨S,l,v,t,z⟩ := q
  refine ⟨R × S,inferInstance,fun i a => u i.1 a * v i.2 a,fun i => (h _).mul (t _),?_⟩
  intro a b
  dsimp only
  rw [y,z,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  ring

lemma PositiveType.pow (p : PositiveType f) (m : ℕ) :
    PositiveType (fun x => f x ^ m) := by
  induction m with
  | zero => simp only [pow_zero];exact .one
  | succ m ih => simp only [pow_succ]; exact ih.mul p

lemma PositiveType.conjugate (p : PositiveType f) :
    PositiveType (fun x => conj (f x)) := by
  obtain ⟨R,k,u,h,y⟩ := p
  refine ⟨R,k,fun i a => conj (u i a),fun i => Complex.continuous_conj.comp (h _),?_⟩
  intro a b
  dsimp only
  rw [y,map_sum]
  simp only [map_mul]

end Charge

#print axioms Charge.PositiveType.cont
#print axioms Charge.PositiveType.one
#print axioms Charge.PositiveType.mul
#print axioms Charge.PositiveType.pow
#print axioms Charge.PositiveType.conjugate

end YMCS.Torus.WilsonLoop.Time
