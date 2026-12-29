import MirrorSums
/-!
# Bounding determinant cost by a product of column sums without a factorial
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

variable {I : Type} [Fintype I] [DecidableEq I]

lemma sign_le (σ : Equiv.Perm I) :
    ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ ≤ 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with g|g <;> simp [g]

lemma permanent (c : I → I → ℝ) (h : ∀ i j, 0 ≤ c i j) :
    (∑ σ : Equiv.Perm I, ∏ j, c (σ j) j) ≤ ∏ j, ∑ i, c i j := by
  let f : Equiv.Perm I → (I → I) := fun σ => σ
  have inj : Function.Injective f := fun _ _ e => Equiv.ext fun j => congrFun e j
  let w := fun p : I → I => ∏ j, c (p j) j
  rw [Fintype.prod_sum (κ:=fun _ : I => I) (fun j i => c i j)]
  change (∑ σ : Equiv.Perm I, w (f σ)) ≤ ∑ p, w p
  rw [← sum_image inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => prod_nonneg fun _ _ => h _ _

theorem column_size {A : Field N → Matrix I I ℂ} {c : I → I → ℝ} {b : ℝ}
    (p : ∀ i j, Size (fun U => A U i j) (c i j)) (g : ∀ j, ∑ i, c i j ≤ b) :
    Size (fun U => (A U).det) (b^Fintype.card I) := by
  simp only [Matrix.det_apply']
  have u (σ : Equiv.Perm I) :
      Size (fun U => ((Equiv.Perm.sign σ:ℤ):ℂ) * ∏ j, A U (σ j) j) (∏ j, c (σ j) j) :=
    (Size.prod (fun j => p (σ j) j) univ).const_mul (sign_le σ)
  refine (Size.sum u univ).le ((permanent c fun i j => (p i j).nn).trans ?_)
  have z := prod_le_prod (s:=univ) (fun j _ => sum_nonneg (fun i _ => (p i j).nn)) (fun j _ => g j)
  simpa using z

#print axioms sign_le
#print axioms permanent
#print axioms column_size

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
