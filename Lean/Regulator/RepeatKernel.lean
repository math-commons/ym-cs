import RepeatGrid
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
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

lemma Double.sum (a : Double M N) (f : Site M → ℝ) :
    ∑ y, f (a.project y) = (∑ x, f x) + ∑ x, f x := by
  obtain ⟨b,j⟩ := a.equiv
  have h := b.sum_comp (fun x => f x.1)
  rw [Fintype.sum_prod_type] at h
  simpa [j,two_smul,sum_add_distrib] using h

lemma Double.distance (a : Double M N) (U : Field (fine l M)) (V : Field M) :
    Vacuum.distance l N ((a.finer l).copy U) (a.copy V) = 2*Vacuum.distance l M U V := by
  simp only [Vacuum.distance,lag,a.prediction,two_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib]
  exact a.sum (fun x => defect (V (x,i) * (Vacuum.predict l M U (x,i))⁻¹))

lemma Double.product (a : Double M N) (f : Site M → ℝ) :
    ∏ y, f (a.project y) = (∏ x, f x)^2 := by
  obtain ⟨b,j⟩ := a.equiv
  have h := b.prod_comp (fun x => f x.1)
  rw [Fintype.prod_prod_type] at h
  simpa [j,prod_pow] using h

lemma Double.kernel (a : Double M N) (U : Field (fine l M)) (V : Field M) (s : ℝ) :
    Slice.kernel l N s ((a.finer l).copy U) (a.copy V) = Slice.kernel l M s U V ^ 2 := by
  have c : Fintype.card (Site N × Axis) = Fintype.card (Site M × Axis) * 2 := by
    obtain ⟨p,_⟩ := a.equiv
    simp [Fintype.card_congr p,mul_right_comm]
  rw [Slice.kernel,Slice.kernel,a.prediction,div_pow,← pow_mul,c]
  congr 1
  rw [std,std,Fintype.prod_prod_type,Fintype.prod_prod_type]
  exact a.product (fun x => ∏ i, Slice.factor s
    ((V * (Vacuum.predict l M U)⁻¹) (x,i)))

end Repeated

end
end YMCS.Torus.Vacuum.Forest
