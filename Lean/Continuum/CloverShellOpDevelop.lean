import CloverShellOpPieces
/-! Expanding every true clover at its actual site, with a separate coefficient for its exact signed center. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

lemma piece_sum (w : Wide N) (g : 0 ≤ β) (p : Label) (x : Site N) (c : ℂ) (U : Field N) :
    (∑ j : Choices β, weightAt c j * placed x (pick β p j) U) = Y β U x p - c := by
  have h := gap_sum w g p (slide (x-pivot N) U)
  have y : addr (x-pivot N) (pivot N) = x := by change pivot N + (x-pivot N) = x; abel
  rw [Y_slide,y,← Fin.sum_univ_eq_sum_range] at h
  simp only [gapBand,sum_sub_distrib] at h
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_unique,weightAt,pick,placed,one_mul,neg_mul,sum_neg_distrib]
  simp only [← sub_eq_add_neg,h]
  simp [sample,Torus.Bridge.Strip.Mask.empty,sub_eq_add_neg]

def strand (p : Fin n → Label) (x : Fin n → Site N) (a : Fin n → Choices β) (U : Field N) :=
  ∏ j, placed (x j) (pick β (p j) (a j)) U

lemma strand_cont (p : Fin n → Label) (x : Fin n → Site N) (a : Fin n → Choices β) :
    Continuous (strand p x a) :=
  continuous_finsetProd _ (fun _ _ => placed_cont _ _ _)

def coeff (d : Fin n → ℂ) (a : Fin n → Choices β) := ∏ j, weightAt (d j) (a j)

theorem develop (w : Wide N) (g : 0 ≤ β) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (d : Fin n → ℂ) :
    expectation β k (shifted β p x d) =
      ∑ a : Fin n → Choices β, coeff d a * expectation β k (strand p x a) := by
  have e : shifted β p x d = fun U =>
      ∑ a : Fin n → Choices β, coeff d a * strand p x a U := by
    funext U
    simp only [shifted,← piece_sum w g,Fintype.prod_sum,prod_mul_distrib,coeff,strand]
  rw [e,mean_range univ (fun a U => coeff d a * strand p x a U)
    (fun a => continuous_const.mul (strand_cont _ _ _))]
  exact sum_congr rfl fun a _ => avg_left _ _ _ _

end Unpaired

end YMCS.Marked.Shell
end
