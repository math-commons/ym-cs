import RectTree
import RectMixed
import RectKernel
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
variable (a : Rect M N)

lemma Rect.energy (U : Field M) : Torus.energy (a.copy U) = a.degree * Torus.energy U := by
  unfold Torus.energy
  rw [← a.sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by
    simp only [face,Rect.copy,a.step]

lemma Rect.powers (h : Tall (2*n+1) M) (U : Field M) :
    (mixed (a.copy U)^n).trace = (a.degree:ℂ)*(mixed U^n).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
  let f (x : Site M) := ∑ c, ∑ s, (mixed U^n) (x,c,s) (x,c,s)
  apply Eq.trans (b := ∑ y, f (a.project y))
  · exact sum_congr rfl fun y _ => sum_congr rfl fun c _ => sum_congr rfl fun s _ =>
      (mixed_diagonal (a.same U y) h (a.more h) (c,s)).symm
  have k := a.split.sum_comp (fun y => f y.1)
  rw [Fintype.sum_prod_type] at k
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_sum] using! k

lemma Rect.terms (h : Tall (2*n+1) M) (U : Field M) :
    ∑ i ∈ range n, summand (mixed (a.copy U)) i =
      (a.degree:ℂ) * ∑ i ∈ range n, summand (mixed U) i := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have p : 2*(i+1)+1 ≤ 2*n+1 := by have := mem_range.mp hi; omega
  rw [summand,summand,a.powers (n := i+1) (fun k => p.trans (h k)),mul_smul_comm]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
