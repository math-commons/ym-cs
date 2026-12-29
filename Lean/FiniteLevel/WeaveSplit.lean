import WeaveProduct
import WeaveSchwarz
/-!
# Split a marked word by the number of unmarked steps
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}

variable {P : Mat I → Prop} {s t : ℕ}

lemma Run.split (a : Run P n s A) (u : m ≤ n) :
    ∃ i j X Y, i+j=s ∧ Run P m i X ∧ Run P (n-m) j Y ∧ A = X*Y := by
  induction a generalizing m with
  | empty =>
    have : m = 0 := by omega
    subst m
    exact ⟨0,0,1,1,rfl,.empty,.empty,(Matrix.one_mul _).symm⟩
  | @step B X n s p x ih =>
    cases m with
    | zero =>
      exact ⟨0,s,1,B*X,Nat.zero_add _,.empty,.step p x,(Matrix.one_mul _).symm⟩
    | succ m =>
      obtain ⟨i,j,L,R,h,l,r,e⟩ := ih (m:=m) (by omega)
      exact ⟨i,j,B*L,R,h,.step p l,by simpa using r,by rw [e,Matrix.mul_assoc]⟩
  | mark p x ih =>
    obtain ⟨i,j,L,R,h,l,r,e⟩ := ih u
    exact ⟨i+1,j,_,R,by omega,.mark p l,r,by rw [e,Matrix.mul_assoc]⟩

lemma Run.peel (a : Run P n s A) (h : 0 < s) :
    ∃ L V R i j, i+j=n ∧ Run P i 0 L ∧ ‖V‖ ≤ 1 ∧ Run P j (s-1) R ∧ A = L*(V*R) := by
  induction a with
  | empty => omega
  | @mark V X n s p x =>
    exact ⟨1,V,X,0,n,Nat.zero_add _,.empty,p,x,(Matrix.one_mul _).symm⟩
  | @step B X n s p x ih =>
    obtain ⟨L,V,R,i,j,e,l,v,r,z⟩ := ih h
    exact ⟨B*L,V,R,i+1,j,by omega,.step p l,v,r,by rw [z,Matrix.mul_assoc]⟩

lemma Run.rotate (a : Run P n s A) (h : 0 < s) :
    ∃ V X, ‖V‖ ≤ 1 ∧ Run P n (s-1) X ∧ trace A = trace (V*X) := by
  obtain ⟨L,V,R,i,j,e,l,v,r,z⟩ := a.peel h
  refine ⟨V,R*L,v,?_,?_⟩
  · simpa only [Nat.add_zero,Nat.add_comm j i,e] using r.join l
  · rw [z,trace_mul_comm,Matrix.mul_assoc]

#print axioms Run.split
#print axioms Run.peel
#print axioms Run.rotate

end Interlace
end YMCS.Torus.WilsonLoop.Time
