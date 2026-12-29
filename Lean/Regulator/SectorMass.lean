import SectorComparison
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
variable {p : Budget} {K J H L v : ℝ} {U : Field M}
variable {ζ : ℂ}
variable {I R N' : Shape} {X₀ Y₀ : Laws I} {X' Y' : Laws R}
    {F₀ w b β q : ℝ} {k : ℤ} {e : Local Y B p.v p.L p.K}

/-- Absolute mass and arbitrary event estimate using only phase information
near the flat locus at the reference stop. The target need not continue. -/
theorem Reporting.mass (d : Reporting p N N' β k X₀ Y₀ X Y X' Y' F₀ B w b c e ζ S)
    (m : Local Y' F₀ (w*p.v) p.L (p.L*q)) (f : Test R) :
    0 < ‖Z N' β k‖ ∧
    Y'.mass / ‖Z N' β k‖ ≤ exp (reportPrice p F₀ B w b c q (e.penalty S)) ∧
    f.variation Y' / ‖Z N' β k‖ ≤ exp (reportPrice p F₀ B w b c q (e.penalty S)) *
      (f.product (Laws.start N' β k) X')^((1-theta m.K m.t F₀)/2) := by
  let V := Laws.start N' β k
  let J := reportPrice p F₀ B w b c q (e.penalty S)
  have v : V.positive := Laws.actual_positive _ _ _
  have z := d.compare (q := q)
  have j := d.target.run
  have g : V.good := Laws.initial _ _ _
  have u := m.laws.moment m.prices d.target (Laws.start_regular _ _ _) g v
  have k (x : Test R) := m.centered.tilt (j.pairs g).1 m.pos m.strength x
  have b : log (V.scale Y'/‖V.trace‖) +
      (m.J/F₀+theta m.K m.t F₀*treePrice R F₀ m.C m.d m.D) ≤ J :=
    (add_le_add_right m.price _).trans z.2
  refine ⟨z.1,?_,(k f).transfer v j g u m.power (m.small.trans (by norm_num)) z.1 b⟩
  have a := (k (Test.sure R)).absolute v j g u m.power m.small
  have h : 0 < ‖V.trace‖ := z.1
  have y := Laws.scale_pos v Y'
  have t := mul_le_mul_of_nonneg_left a (div_pos y h).le
  have i := exp_le_exp.mpr b
  rw [exp_add,exp_log (div_pos y h)] at i
  have x := t.trans i
  rw [div_mul_div_comm,mul_comm (V.scale Y'),mul_div_mul_right _ _ y.ne'] at x
  simp only [Test.variation,Test.sure,mul_one] at x
  exact x

end
end YMCS.Torus.Vacuum.Forest
