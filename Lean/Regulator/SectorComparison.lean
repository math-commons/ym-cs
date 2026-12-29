import UniformAlignment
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

theorem Alignment.prefix (h : Alignment p e ζ S) (r : Grid p W X₀ Y₀ F₀)
    (d : Path p W X₀ Y₀ F₀ X Y B) :
    0 < ‖W.trace‖ ∧ log (W.scale Y₀ / ‖W.trace‖) ≤
      log 8 + e.penalty S + 2*p.R/B + p.C/p.a*p.v*F₀ := by
  have v := d.continue_grid r
  have a := h.calibrate v.1
  have u := v.2
  unfold reserve Budget.fee at u
  have j := a.2
  rw [log_div (Laws.scale_pos r.positive _).ne' a.1.ne'] at j ⊢
  refine ⟨a.1,?_⟩
  linarith only [u,j,
    mul_nonneg (mul_nonneg (div_nonneg p.cost p.ap.le) p.vol) v.1.large.1.le,
    div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.residual) r.large.1.le]

structure Reporting (p : Budget) (N N' : Shape) (β : ℝ) (k : ℤ)
    (X₀ Y₀ : Laws I) (X Y : Laws M) (X' Y' : Laws R)
    (F₀ B w b c : ℝ) (e : Local Y B p.v p.L p.K) (ζ : ℂ) (S : ℝ) where
  large : p.large β
  before : Path p (Laws.start N β k) (Laws.start N β k) (Laws.start N β k) β X₀ Y₀ F₀
  after : Path p (Laws.start N β k) X₀ Y₀ F₀ X Y B
  stop : Alignment p e ζ S
  target : Physical (Laws.start N' β k) X' Y'
  weight : 0 ≤ w
  pressure : Pressure (Laws.start N β k) (Laws.start N' β k) w c
  cover : Y'.loss 1 - w*Y₀.loss 1 ≤ w*b

def reportPrice (p : Budget) (F₀ B w b c q T : ℝ) :=
  w*(log 8 + T + 2*p.R/B + b + 7*c) + p.L*q/F₀ + (p.C/p.a + p.L)*(w*p.v)*F₀

theorem Reporting.compare (d : Reporting p N N' β k X₀ Y₀ X Y X' Y' F₀ B w b c e ζ S) :
    0 < ‖Z N' β k‖ ∧
    log ((Laws.start N' β k).scale Y'/‖Z N' β k‖) + (p.L*(w*p.v)*F₀ + p.L*q/F₀) ≤
      reportPrice p F₀ B w b c q (e.penalty S) := by
  have a := d.before.from_start d.large
  have h := d.stop.prefix a d.after
  have j := d.pressure.compare h.1 a.positive (Laws.actual_positive _ _ _) d.cover
  change _ ∧ log ((Laws.start N' β k).scale Y'/‖(Laws.start N' β k).trace‖) + _ ≤ _
  unfold reportPrice
  exact ⟨j.1,by linarith only [j.2,mul_le_mul_of_nonneg_left h.2 d.weight]⟩

end
end YMCS.Torus.Vacuum.Forest
