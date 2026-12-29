import LoopTimeChargeTestPos
/-!
# Entire functions of the twist with finite continuous coefficients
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

variable {X : Type} [TopologicalSpace X]

def Separated (F : ℂ → X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℂ → ℂ) (b : I → X → ℂ),
    (∀ i, Differentiable ℂ (a i)) ∧ (∀ i, Continuous (b i)) ∧
      ∀ z x, F z x = ∑ i, a i z * b i x

namespace Separated
variable {F G : ℂ → X → ℂ}

lemma const {f : X → ℂ} (c : Continuous f) : Separated (fun _ => f) :=
  ⟨Unit,inferInstance,fun _ _ => 1,fun _ => f,fun _ => differentiable_const _,fun _ => c,by simp⟩

lemma scalar {f : ℂ → ℂ} (d : Differentiable ℂ f) : Separated (fun z (_ : X) => f z) :=
  ⟨Unit,inferInstance,fun _ => f,fun _ _ => 1,fun _ => d,fun _ => continuous_const,by simp⟩

lemma add (a : Separated F) (b : Separated G) : Separated (fun z x => F z x + G z x) := by
  obtain ⟨I,i,u,v,t,h,e⟩ := a
  obtain ⟨J,j,w,y,p,c,r⟩ := b
  refine ⟨I ⊕ J,inferInstance,Sum.elim u w,Sum.elim v y,?_,?_,?_⟩
  · rintro (a|b)
    · exact t a
    · exact p b
  · rintro (a|b)
    · exact h a
    · exact c b
  · simp [e,r,Fintype.sum_sum_type]

lemma mul (a : Separated F) (b : Separated G) : Separated (fun z x => F z x * G z x) := by
  obtain ⟨I,i,u,v,t,h,e⟩ := a
  obtain ⟨J,j,w,y,p,c,r⟩ := b
  refine ⟨I × J,inferInstance,fun m z => u m.1 z * w m.2 z,
    fun m x => v m.1 x * y m.2 x,fun m => (t _).mul (p _),fun m => (h _).mul (c _),?_⟩
  intro z x
  dsimp only
  rw [e,r,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

end Separated

end Charge

#print axioms Charge.Separated.const
#print axioms Charge.Separated.scalar
#print axioms Charge.Separated.add
#print axioms Charge.Separated.mul

end YMCS.Torus.WilsonLoop.Time
