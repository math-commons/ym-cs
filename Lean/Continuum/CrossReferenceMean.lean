import CrossWilsonTilt

/-!
# The deterministic center may be chosen freely

The source can be centered at the periodic Gaussian mean, for instance.
The one-line estimate then also controls the actual mean of the box.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut

variable {N : Shape} {β : ℝ} {k : ℤ} {o : Mesh 1} {l : ℕ} {b : ℝ}
variable {s : Fin l → ℤ}

def centerCost (k : ℤ) (o : Mesh 1) (s : Fin l → ℤ) (b : ℝ) :=
  columnRead o.sides (beta 1 o.a) k (fun z => |deviation b s z|)

lemma deviation_shift (h : 0 < l) (b c : ℝ) (s : Fin l → ℤ) (z : ℤ → ℝ) :
    deviation b s z = deviation c s z + (c-b) := by
  have a : (l:ℝ) ≠ 0 := by positivity
  simp only [deviation,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

lemma column_mean_zero (k : ℤ) (o : Mesh 1) (s : Fin l → ℤ) :
    columnRead o.sides (beta 1 o.a) k (deviation (columnCenter k o) s) = 0 := by
  simp only [columnRead,readReal,Function.comp_apply,deviation_eq,expect_factor,
    line_null,mul_zero,Complex.zero_re]

lemma column_constant (k : ℤ) (o : Mesh 1) (b : ℝ) :
    columnRead o.sides (beta 1 o.a) k (fun _ => b) = b :=
  real_const (beta_pos o).le k _ b

lemma column_mean (k : ℤ) (o : Mesh 1) (h : 0 < l) (s : Fin l → ℤ) (b : ℝ) :
    columnRead o.sides (beta 1 o.a) k (deviation b s) = columnCenter k o - b := by
  have e := funext (deviation_shift h b (columnCenter k o) s)
  rw [e,column_add _ _ _ (deviation_cont _ _) continuous_const,
    column_mean_zero,column_constant,zero_add]

lemma center_cost_lower (k : ℤ) (h : 4 ≤ (o.sides 0).val) (u : 0 < l)
    (s : Fin l → ℤ) (b : ℝ) :
    |columnCenter k o - b| ≤ centerCost k o s b := by
  rw [← column_mean k o u s b]
  have c := deviation_cont b s
  refine abs_le.mpr ⟨?_,column_mono (beta_pos o).le k h c c.abs (fun z => le_abs_self _)⟩
  have e := column_mono (f:=fun z => 0 - deviation b s z) (g:=fun z => |deviation b s z|)
    (beta_pos o).le k h (continuous_const.sub c) c.abs
    (fun z => by rw [zero_sub]; exact neg_le_abs _)
  rw [column_sub _ _ _ continuous_const c,column_constant,zero_sub] at e
  exact neg_le.mp e

theorem center_cost_upper (k : ℤ) (h : 4 ≤ (o.sides 0).val) (u : 0 < l)
    (s : Fin l → ℤ) (b : ℝ) :
    absoluteMean k o s ≤ 2 * centerCost k o s b := by
  have e (z) : |fluctuation k o s z| ≤ |deviation b s z| + |columnCenter k o - b| := by
    rw [fluctuation,deviation_shift u _ b,abs_sub_comm (columnCenter k o) b]
    exact abs_add_le _ _
  have c : Continuous (fun z => |deviation b s z|) := (deviation_cont ..).abs
  have r := column_mono (f:=fun z => |fluctuation k o s z|)
    (g:=fun z => |deviation b s z| + |columnCenter k o - b|)
    (beta_pos o).le k h (fluctuation_cont k o s).abs (c.add continuous_const) e
  rw [column_add _ _ _ c continuous_const,column_constant] at r
  rw [two_mul]
  exact r.trans (add_le_add le_rfl (center_cost_lower k h u s b))

end YMCS.Marked.XJ.Match.Cross.Gram.Board
