import CrossLineMean

/-!
# A positive expectation on the spatial slice

Refresh all links outside the slice. This replaces the real part of the
normalized density by the nonnegative continuous slice density. No
positivity of the full field law enters the argument.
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

open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion
open Twist
variable {N : Shape} {β : ℝ} {k : ℤ} {A B m l : ℕ}
variable {F : Field N → ℝ}

def readReal (β : ℝ) (k : ℤ) (F : Field N → ℝ) :=
  (expectation β k (fun U => (F U : ℂ))).re

theorem read_real_eq (β : ℝ) (k : ℤ) (c : Continuous F) :
    readReal β k F = ∫ U, F U * Block.rho β k U ∂prior N := by
  have t := (density_continuous (N:=N) β k).mul (Complex.continuous_ofReal.comp c)
  have h := (t.div_const (Torus.Z N β k)).integrable_of_hasCompactSupport (μ:=prior N)
    (.of_compactSpace _)
  rw [readReal,expectation,← integral_div]
  refine (integral_re h).symm.trans ?_
  refine integral_congr_ae (.of_forall fun U => ?_)
  change (Torus.density β k U * (F U : ℂ) / Torus.Z N β k).re = _
  rw [mul_comm,mul_div_assoc,Complex.re_ofReal_mul]
  rfl

lemma refresh_read {f : Field (Conditional.box A B m l) → ℝ} (c : Continuous f)
    (s : ∀ U V, Conditional.atSlice A B m l U = Conditional.atSlice A B m l V → f U = f V)
    (β : ℝ) (k : ℤ) :
    readReal β k f = ∫ U, f U * Thermal.canonical β k A B m l U
      ∂prior (Conditional.box A B m l) := by
  let μ := prior (Conditional.box A B m l)
  let G := fun U => f U * Block.rho β k U
  have t : Continuous G := c.mul (Block.rho_cont _ _ _)
  have h := Thermal.refresh_law A B m l
  have v : Integrable (fun z => G (Thermal.refresh A B m l z)) (μ.prod μ) :=
    (t.comp (Thermal.refresh_cont A B m l)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have e : (∫ z, G (Thermal.refresh A B m l z) ∂μ.prod μ) = ∫ z, G z ∂μ := by
    have w : AEStronglyMeasurable G (Measure.map (Thermal.refresh A B m l) (μ.prod μ)) :=
      t.aestronglyMeasurable
    rw [← integral_map h.measurable.aemeasurable w,h.map_eq]
  rw [read_real_eq _ _ c]
  refine e.symm.trans ((integral_prod _ v).trans ?_)
  refine integral_congr_ae (.of_forall fun U => ?_)
  have e' (V) : f (Thermal.refresh A B m l (U,V)) = f U :=
    s _ _ (Thermal.replace_read _ _)
  simp only [G,e',integral_const_mul]
  rfl

def PlaneRead (F : Field N → ℝ) :=
  ∀ U V, (∀ x : Site N, x 2 = 0 → ∀ i : Axis, i ≠ 2 → U (x,i) = V (x,i)) → F U = F V

lemma slice_links {U V : Field (Conditional.box A B m l)}
    (s : Conditional.atSlice A B m l U = Conditional.atSlice A B m l V)
    (x : Site (Conditional.box A B m l))
    (hx : x 2 = Plane.clock (N:=Conditional.box A B m l) (Twist.stamp A B m l) (Twist.level m l))
    (i : Axis) (hi : i ≠ 2) : U (x,i) = V (x,i) := by
  let e := Twist.stamp A B m l
  have w (j : Fin 2) : U (x,j.castSucc) = V (x,j.castSucc) := by
    have h : Plane.point (N:=Conditional.box A B m l) e ((x 0,x 1),Twist.level m l) = x := by
      funext d
      fin_cases d
      · rfl
      · rfl
      · exact hx.symm
    have z := congrFun s ((x 0,x 1),j)
    let y := Plane.point (N:=Conditional.box A B m l) e ((x 0,x 1),Twist.level m l)
    change U (y,j.castSucc) = V (y,j.castSucc) at z
    unfold y at z
    rw [h] at z
    exact z
  fin_cases i
  · exact w 0
  · exact w 1
  · exact (hi rfl).elim

lemma plane_box (g : 0 ≤ β) (k : ℤ) {f : Field (Conditional.box A B m l) → ℝ}
    (c : Continuous f) (s : PlaneRead f) (p : ∀ U, 0 ≤ f U) : 0 ≤ readReal β k f := by
  let N := Conditional.box A B m l
  let z := Plane.clock (N:=N) (Twist.stamp A B m l) (Twist.level m l)
  let v : Site N := Pi.single 2 z
  have cv : Continuous (slide v) :=
    continuous_pi fun _ => continuous_apply _
  have a : readReal β k f = readReal β k (f ∘ slide v) := by
    exact congrArg Complex.re (same_expectation (slide_law v) (fun U => density_slide v U β k) _
      (Complex.continuous_ofReal.comp c))
  have b (U V) (h : Conditional.atSlice A B m l U = Conditional.atSlice A B m l V) :
      f (slide v U) = f (slide v V) := by
    apply s
    intro x hx i hi
    apply slice_links h _ _ i hi
    change x 2 + (Pi.single 2 z : Site N) 2 = z
    rw [Pi.single_eq_same,hx,zero_add]
  rw [a,refresh_read (c.comp cv) b]
  exact integral_nonneg fun U => mul_nonneg (p _) (Thermal.exact_nonnegative g k m l _)

lemma plane_shape (h : 4 ≤ (N 2).val) :
    ∃ A B m, N = Conditional.box A B m 0 := by
  refine ⟨(N 0).val,(N 1).val,(N 2).val-4,?_⟩
  funext i
  apply Subtype.ext
  fin_cases i
  · exact (max_eq_right (N 0).property).symm
  · exact (max_eq_right (N 1).property).symm
  · change (N 2).val = max 1 ((N 2).val-4+1+(0+1)+2*(0+1))
    omega

theorem plane_positive (g : 0 ≤ β) (k : ℤ) (h : 4 ≤ (N 2).val) (c : Continuous F)
    (s : PlaneRead F) (p : ∀ U, 0 ≤ F U) : 0 ≤ readReal β k F := by
  obtain ⟨A,B,m,rfl⟩ := plane_shape h
  exact plane_box g k c s p

end YMCS.Marked.XJ.Match.Cross.Gram.Board
