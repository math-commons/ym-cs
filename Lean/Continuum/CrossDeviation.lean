import CrossColumnMoment

/-!
# The half-period pair from one absolute deviation

The two stretches have the same law after a translation and a reversal
of the summation order. Only one of their absolute deviations is needed.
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

def fluctuation (k : ℤ) (o : Mesh 1) (s : Fin l → ℤ) :=
  deviation (columnCenter k o) s

def variance (k : ℤ) (o : Mesh 1) (s : Fin l → ℤ) :=
  columnRead o.sides (beta 1 o.a) k (fun z => fluctuation k o s z ^ 2)

def absoluteMean (k : ℤ) (o : Mesh 1) (s : Fin l → ℤ) :=
  columnRead o.sides (beta 1 o.a) k (fun z => |fluctuation k o s z|)

lemma fluctuation_cont (k : ℤ) (o : Mesh 1) (s : Fin l → ℤ) :
    Continuous (fluctuation k o s) := deviation_cont _ _

lemma absolute_nonneg (k : ℤ) (h : 4 ≤ (o.sides 0).val) (s : Fin l → ℤ) :
    0 ≤ absoluteMean k o s :=
  column_positive (beta_pos o).le k h (fluctuation_cont k o s).abs (fun _ => abs_nonneg _)

lemma tick_translate (i : Fin l) :
    oddTick l i + (4*(l:ℤ)-1) = evenTick l (Fin.revPerm i) := by
  simp only [oddTick,evenTick,Fin.revPerm_apply,Fin.val_rev]
  omega

lemma stretch_translate (k : ℤ) (o : Mesh 1) (l : ℕ) (U : Field o.sides) :
    fluctuation k o (oddTick l) (column (beta 1 o.a) (slide (clockStep o.sides (4*(l:ℤ)-1)) U)) =
      fluctuation k o (evenTick l) (column (beta 1 o.a) U) := by
  have e (i : Fin l) :
      addr (clockStep o.sides (4*(l:ℤ)-1)) (clockStep o.sides (oddTick l i)) =
        clockStep o.sides (evenTick l (Fin.revPerm i)) := by
    change clockStep o.sides (oddTick l i) + clockStep o.sides (4*(l:ℤ)-1) = _
    rw [← tick_translate]
    simp [clockStep,Pi.single_add]
  unfold fluctuation deviation
  apply congrArg (fun r : ℝ => (l:ℝ)⁻¹ * r)
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [column,Y_slide,e]

lemma variance_same (k : ℤ) (o : Mesh 1) (l : ℕ) :
    variance k o (oddTick l) = variance k o (evenTick l) := by
  let F := fun U : Field o.sides =>
    ((fluctuation k o (oddTick l) (column (beta 1 o.a) U) ^ 2 : ℝ) : ℂ)
  have c : Continuous F := Complex.continuous_ofReal.comp
    (((fluctuation_cont ..).comp (column_cont _ _)).pow _)
  have a := same_expectation (slide_law (clockStep o.sides (4*(l:ℤ)-1)))
    (fun U => density_slide _ U (beta 1 o.a) k) F c
  unfold variance columnRead readReal
  apply congrArg Complex.re
  refine a.trans ?_
  simp only [F,Function.comp_apply,stretch_translate]

theorem stretches_product (k : ℤ) (o : Mesh 1) (l : ℕ) :
    lineProduct k (Cyclic.diag 0) o l =
      2 * columnRead o.sides (beta 1 o.a) k (fun z =>
        fluctuation k o (evenTick l) z * fluctuation k o (oddTick l) z) := by
  rw [line_product_eq,mul_assoc]
  congr 1
  simp only [columnRead,readReal,Function.comp_apply,fluctuation,Complex.ofReal_mul,deviation_eq,
    mul_mul_mul_comm ((o.a:ℂ)^3) _ ((o.a:ℂ)^3),expect_factor,lineCross,pairRead]
  rw [← pow_add,show (3:ℕ)+3 = 6 by decide,← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem stretches_upper (k : ℤ) (h : 4 ≤ (o.sides 0).val) (l : ℕ) :
    lineProduct k (Cyclic.diag 0) o l ≤ 2 * variance k o (evenTick l) := by
  let f := fluctuation k o (evenTick l)
  let g := fluctuation k o (oddTick l)
  have a : Continuous f := fluctuation_cont ..
  have b : Continuous g := fluctuation_cont ..
  have e := column_mono (f:=fun z => 2*(f z*g z)) (g:=fun z => f z ^ 2 + g z ^ 2)
    (beta_pos o).le k h (continuous_const.mul (a.mul b)) ((a.pow _).add (b.pow _))
    (fun z => by nlinarith [sq_nonneg (f z - g z)])
  rw [column_mul (f:=fun z => f z*g z) _ _ _ _ (a.mul b),
    column_add (f:=fun z => f z ^ 2) (g:=fun z => g z ^ 2) _ _ _ (a.pow _) (b.pow _)] at e
  rw [stretches_product]
  refine e.trans ?_
  change variance k o (evenTick l) + variance k o (oddTick l) ≤ _
  rw [variance_same,two_mul]

lemma variance_truncate {t : ℝ} (d : 0 < t) (x : ℝ) :
    x^2 ≤ t * |x| + (t^2)⁻¹ * x^4 := by
  rcases le_total |x| t with e|e
  · have a := mul_le_mul_of_nonneg_right e (abs_nonneg x)
    rw [← sq,sq_abs] at a
    exact a.trans (le_add_of_nonneg_right (by positivity))
  have a := pow_le_pow_left₀ d.le e 2
  rw [sq_abs] at a
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left a (sq_nonneg x)]

theorem variance_bound (k : ℤ) (h : 4 ≤ (o.sides 0).val) (u : 0 < l)
    (s : Fin l → ℤ) {t : ℝ} (d : 0 < t) :
    variance k o s ≤ t * absoluteMean k o s + (t^2)⁻¹ * columnMoment k o := by
  let F := fluctuation k o s
  let G := averageFourth (columnCenter k o) s
  have a : Continuous F := fluctuation_cont ..
  have b : Continuous G := fourth_cont ..
  have c : Continuous (fun z => t * |F z|) := continuous_const.mul a.abs
  have r : Continuous (fun z => (t^2)⁻¹ * G z) := continuous_const.mul b
  have e (z) : F z ^ 2 ≤ t * |F z| + (t^2)⁻¹ * G z :=
    (variance_truncate d _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (fourth_mean u _ _ _) (by positivity)))
  refine (column_mono (beta_pos o).le k h (a.pow _) (c.add r) e).trans ?_
  change columnRead _ _ _ (fun z => t * |F z| + (t^2)⁻¹ * G z) ≤ _
  rw [column_add _ _ _ c r,column_mul (f:=fun z => |F z|) _ _ _ _ a.abs,
    column_mul _ _ _ _ b]
  unfold G
  rw [fourth_read k o u]
  exact le_rfl

end YMCS.Marked.XJ.Match.Cross.Gram.Board
