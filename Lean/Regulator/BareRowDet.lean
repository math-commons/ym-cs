import HistoryIteration
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace WilsonBall
variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ℝ}


/-- Expand the determinant, then drop the exclusion between columns. -/
theorem row_determinant (A : Matrix ι ι ℂ) (h : ∀ i, ∑ j, ‖A i j‖ ≤ C) :
    ‖A.det‖ ≤ C^Fintype.card ι := by
  let f := fun g : ι → ι => ∏ i, ‖A i (g i)‖
  let fn := fun σ : Equiv.Perm ι => (σ : ι → ι)
  have e : Function.Injective fn := fun _ _ g => Equiv.ext (congrFun g)
  calc
    ‖A.det‖ ≤ ∑ σ : Equiv.Perm ι, f (fn σ) := by
      rw [← det_transpose A,det_apply']
      refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
      have a : ‖(↑↑(Equiv.Perm.sign σ):ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with g|g <;> simp [g]
      rw [norm_mul,a,one_mul,norm_prod]
      exact le_rfl
    _ ≤ ∏ i, ∑ j, ‖A i j‖ := by
      rw [← sum_image e.injOn,prod_univ_sum]
      exact sum_le_sum_of_subset_of_nonneg (by intro g _; simp)
        (fun _ _ _ => prod_nonneg fun _ _ => norm_nonneg _)
    _ ≤ _ := by
      simpa using prod_le_prod (s := univ) (fun i _ => sum_nonneg fun _ _ => norm_nonneg _)
        (fun i _ => h i)

end WilsonBall

end
end YMCS.Torus.Vacuum.Forest
