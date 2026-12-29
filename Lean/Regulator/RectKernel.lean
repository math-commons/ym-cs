import RectGrid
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
lemma Rect.sum (a : Rect M N) (f : Site M → ℝ) :
    ∑ y, f (a.project y) = (a.degree:ℝ)*∑ x, f x := by
  obtain ⟨b,j⟩ := a.equiv
  have h := b.sum_comp (fun x => f x.1)
  rw [Fintype.sum_prod_type] at h
  simpa [j,Rect.degree,nsmul_eq_mul,mul_sum] using h

lemma Rect.distance (a : Rect M N) (U : Field (fine l M)) (V : Field M) :
    Vacuum.distance l N ((a.finer l).copy U) (a.copy V) = a.degree*Vacuum.distance l M U V := by
  simp only [Vacuum.distance,lag,a.prediction,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  exact a.sum (fun x => defect (V (x,i) * (Vacuum.predict l M U (x,i))⁻¹))

lemma Rect.product (a : Rect M N) (f : Site M → ℝ) :
    ∏ y, f (a.project y) = (∏ x, f x)^a.degree := by
  obtain ⟨b,j⟩ := a.equiv
  have h := b.prod_comp (fun x => f x.1)
  rw [Fintype.prod_prod_type] at h
  simpa [j,prod_pow,Rect.degree] using h

lemma Rect.kernel (a : Rect M N) (U : Field (fine l M)) (V : Field M) (s : ℝ) :
    Slice.kernel l N s ((a.finer l).copy U) (a.copy V) = Slice.kernel l M s U V ^ a.degree := by
  have c : Fintype.card (Site N × Axis) = Fintype.card (Site M × Axis) * a.degree := by
    obtain ⟨p,_⟩ := a.equiv
    simp [Fintype.card_congr p,mul_right_comm,Rect.degree]
  rw [Slice.kernel,Slice.kernel,a.prediction,div_pow,← pow_mul,c]
  congr 1
  rw [std,std,Fintype.prod_prod_type,Fintype.prod_prod_type]
  exact a.product (fun x => ∏ i, Slice.factor s
    ((V * (Vacuum.predict l M U)⁻¹) (x,i)))

end Repeated

end
end YMCS.Torus.Vacuum.Forest
