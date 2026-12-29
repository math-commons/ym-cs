import BareRowDet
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


open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.SpectralRows YMCS.SpatialCost

lemma free_rows (w : Warrant r K) (M : Shape) :
    ∃ V : Matrix (State M) (State M) ℂ, V * dirac (1:Field M) = 1 ∧
      ∀ a, ∑ b, ‖V a b‖ ≤ K := by
  obtain ⟨V,h,_,b⟩ := w.available M (J := Unit) (fun _ => YMCS.Ward.Path.locate (0:Site M))
  let v : Value (Unit →₀ ℕ) := ⟨fun _ => 1,by simp, rfl,by simp⟩
  refine ⟨ev v V,?_,fun a => le_trans ?_ (b a)⟩
  · have e := congrArg (evaluate v).mapMatrix h
    rw [map_mul,map_one] at e
    rw [← ev_embed v (dirac (1:Field M))]
    exact e
  · exact sum_le_sum fun i _ => (YMCS.Evaluation.contract v (V a i)).trans (boundNorm _ _)

theorem free_bill (w : Warrant r K) (M : Shape) :
    1 ≤ ‖(dirac (1:Field M)).det‖ * K^Fintype.card (State M) := by
  obtain ⟨V,h,b⟩ := free_rows w M
  have g := congrArg (fun A => ‖A.det‖) h
  rw [det_mul,det_one,norm_one,norm_mul,mul_comm] at g
  exact g.ge.trans (mul_le_mul_of_nonneg_left (row_determinant V b) (norm_nonneg _))

end WilsonBall

end
end YMCS.Torus.Vacuum.Forest
