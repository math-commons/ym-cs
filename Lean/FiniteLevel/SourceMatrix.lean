import SourceAlgebra
/-!
# Matrix products, traces and the two orientations of a link
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Cost
variable {P Q : Field N → ℂ} {x y : ℝ}

open Matrix

lemma prod {I : Type} [Fintype I] (P : I → Field N → ℂ)
    (h : ∀ i, Cost (P i) x) :
    Cost (fun U => ∏ i, P i U) (x^Fintype.card I) := by
  have a (s : Finset I) : Cost (fun U => ∏ i ∈ s, P i U) (x^s.card) := by
    induction s using Finset.induction_on with
    | empty => simpa using scalar N 1
    | @insert i s t ih =>
      simp only [prod_insert t,card_insert_of_notMem t,pow_succ',mul_comm _ (x^_)]
      simpa only [mul_comm x] using (h i).mul ih
  simpa using a univ

def Entries (A : Field N → Block) (c : ℝ) :=
  ∀ i j, Cost (fun U => A U i j) c

variable {A B : Field N → Block}
lemma Entries.product (a : Entries A x) (b : Entries B y) :
    Entries (fun U => A U * B U) (2*(x*y)) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,two_mul]
  exact ((a i 0).mul (b 0 j)).add ((a i 1).mul (b 1 j))

lemma Entries.tr (a : Entries A x) : Cost (fun U => (A U).trace) (2*x) := by
  simp only [Matrix.trace_fin_two,two_mul]
  exact (a 0 0).add (a 1 1)

structure PathCost (f : Field N → SU) (c : ℝ) : Prop where
  direct : Entries (fun U => (f U).val) c
  reverse : Entries (fun U => ((f U)⁻¹).val) c

variable {f g : Field N → SU}

lemma PathCost.inv (a : PathCost f x) : PathCost (fun U => (f U)⁻¹) x :=
  ⟨a.reverse,by simpa only [inv_inv] using a.direct⟩

lemma PathCost.join (a : PathCost f x) (b : PathCost g y) :
    PathCost (fun U => f U * g U) (2*(x*y)) := by
  refine ⟨a.direct.product b.direct,?_⟩
  simp only [_root_.mul_inv_rev,mul_comm x y]
  exact b.reverse.product a.reverse

lemma link (e : Place N) : PathCost (fun U => U e) 1 := by
  constructor
  · intro i j
    exact atom e (f:=fun g => g.val i j) ((continuous_id (X:=SU)).subtype_val.matrix_elem i j) fun g => entry_le g.property i j
  · intro i j
    exact atom e (f:=fun g => (g⁻¹).val i j) ((show Continuous (fun g : SU => g⁻¹) from continuous_inv).subtype_val.matrix_elem i j) fun g =>
      entry_le (g⁻¹).property i j

lemma onePath (N : Shape) : PathCost (N:=N) (fun _ => 1) 1 := by
  have h : Entries (fun _ : Field N => (1:SU).val) 1 :=
    fun i j => (scalar N _).mono (entry_le (1:SU).property i j)
  exact ⟨h,by simpa only [inv_one] using h⟩

end Cost

end SiteCut

#print axioms SiteCut.Cost.prod
#print axioms SiteCut.Cost.Entries.product
#print axioms SiteCut.Cost.Entries.tr
#print axioms SiteCut.Cost.PathCost.inv
#print axioms SiteCut.Cost.PathCost.join
#print axioms SiteCut.Cost.link
#print axioms SiteCut.Cost.onePath

end FiveBox
end YMCS.Marked.FiniteLevel
