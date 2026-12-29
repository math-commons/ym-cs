import TorusMarkAbsolute
import TorusMarkFaces
/-! Bound the normalization factor from below and evaluate it exactly at zero level. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}

def ratio (N : Shape) (β : ℝ) (k : ℤ) := majorant N β k / ‖Z N β k‖

lemma zpos (g : 0 ≤ β) (k : ℤ) (N : Shape) : 0 < ‖Z N β k‖ :=
  (strict_trace N g k).2.trans_le (Complex.re_le_norm _)

lemma normal_le (β : ℝ) (k : ℤ) (N : Shape) :
    ‖Z N β k‖ ≤ majorant N β k :=
  Real.le_sqrt_of_sq_le (common_kernel β k (prior N))

lemma ratio_one_le (g : 0 ≤ β) (k : ℤ) (N : Shape) : 1 ≤ ratio N β k :=
  (one_le_div (zpos g k N)).mpr (normal_le _ _ _)

theorem ratio_zero (N : Shape) (g : 0 ≤ β) : ratio N β 0 = 1 := by
  have p : paired (N:=N) β 0 = Torus.gauge β := by
    funext U
    simp [paired,determinant]
  have t : (Z N β 0).re = mass N (Torus.gauge β) := by
    simp [Z,density,determinant,integral_complex_ofReal,mass]
  obtain ⟨x,y⟩ := strict_trace N g 0
  have r : ‖Z N β 0‖ = (Z N β 0).re := by
    conv_lhs => rw [x,Complex.norm_real,Real.norm_of_nonneg y.le]
  rw [ratio,majorant,p,← sq,← t,Real.sqrt_sq y.le,r,div_self y.ne']

lemma both_positive (g : 0 ≤ β) (k : ℤ) (N : Shape) :
    0 < mass N (Torus.gauge β) ∧ 0 < mass N (paired β k) := by
  have w := Real.sqrt_pos.mp ((zpos g k N).trans_le (normal_le β k N))
  have h : 0 ≤ mass N (Torus.gauge β) := integral_nonneg fun U => (gauge_pos β U).le
  exact ⟨pos_of_mul_pos_left w (integral_nonneg fun U => paired_nonneg β k U),
    pos_of_mul_pos_right w h⟩

end YMCS.Marked.Stencil
end
