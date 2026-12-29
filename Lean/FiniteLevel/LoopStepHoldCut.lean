import LoopStepAspect
import WeaveBound
/-!
# Doubling a repeated prefix by cutting a cyclic trace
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

namespace Wind
open Interlace
open WilsonSlice (Mat)
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]
variable {P : Mat I → Prop} {X Y : Mat I} {n m : ℕ}

lemma power (p : P X) (n : ℕ) : Run P n 0 (X^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .empty
  | succ n h => rw [pow_succ']; exact .step p h

lemma split (h : Run P (n+n-m) 0 Y) (v : m ≤ n) :
    ∃ B C, Run P (n-m) 0 B ∧ Run P n 0 C ∧ Y=B*C := by
  obtain ⟨i,j,B,C,e,b,c,w⟩ := h.split (show n-m ≤ n+n-m by omega)
  have a : i=0 := by omega
  have d : j=0 := by omega
  subst i j
  rw [show n+n-m-(n-m)=n by omega] at c
  exact ⟨B,C,b,c,w⟩

lemma twice (s : ∀ X, P X → Xᴴ = X) (p : P X)
    {B : Mat I} (b : Run P (n-m) 0 B) (u : 1 ≤ m) (v : m ≤ n) :
    ∃ Z, Run P (n+n-(m+1)) 0 Z ∧
      trace ((X^m*B)ᴴ*(X^m*B)) = trace (X^(m+1)*Z) := by
  have c : Run P (n-m) 0 Bᴴ := b.adj (fun Y h => by rwa [s _ h])
  refine ⟨X^(m-1)*(B*Bᴴ),?_,?_⟩
  · rw [show n+n-(m+1) = m-1+(n-m+(n-m)) by omega]
    exact (power p _).join (b.join c)
  · rw [conjTranspose_mul,conjTranspose_pow,s _ p,Matrix.mul_assoc,trace_mul_comm Bᴴ]
    rw [show X^(m+1)*(X^(m-1)*(B*Bᴴ))=X^m*(X^m*(B*Bᴴ)) by
      rw [← Matrix.mul_assoc,← pow_add,← Matrix.mul_assoc (X^m),← pow_add,
        show m+1+(m-1)=m+m by omega]]
    simp only [Matrix.mul_assoc]

end Wind
end Step

#print axioms Step.Wind.power
#print axioms Step.Wind.split
#print axioms Step.Wind.twice

end YMCS.Torus.WilsonLoop.Time
