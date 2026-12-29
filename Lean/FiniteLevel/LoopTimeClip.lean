import LoopTimeArea
/-!
# A bounded replacement for a difference controlled only on the support of the cutoff
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open MomentCap
variable {β d : ℝ} {k : ℤ} {m : ℕ} {i : Axis}
variable {A B : Layer N i}

def clipped (d : ℝ) (z : ℂ) : ℂ := z / ((max d ‖z‖:ℝ):ℂ)

lemma clip_den (h : 0 < d) (z : ℂ) : ((max d ‖z‖:ℝ):ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr ((h.trans_le (le_max_left _ _)).ne')

lemma clip_cont (h : 0 < d) : Continuous (clipped d) :=
  continuous_id.div (Complex.continuous_ofReal.comp
    (continuous_const.max continuous_id.norm)) (clip_den h)

lemma clip_le (h : 0 < d) (z : ℂ) : ‖clipped d z‖ ≤ 1 := by
  have v := h.trans_le (le_max_left d ‖z‖)
  rw [clipped,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos v,div_le_iff₀ v,one_mul]
  exact le_max_right _ _

lemma clip_recovers (h : 0 < d) {z : ℂ} (p : ‖z‖ ≤ d) : z = d * clipped d z := by
  rw [clipped,max_eq_left p,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')]

def difference (h : 0 < d) (e : A.atSite i = B.atSite i) : Layer N i where
  atSite := A.atSite
  fn U := clipped d (A.fn U - B.fn U)
  cont := (clip_cont h).comp (A.cont.sub B.cont)
  bound _ := clip_le h _
  depends U V v := by
    have a := B.depends U V (fun x j k b => v x j (k.trans e.symm) b)
    rw [a,A.depends U V v]

def neutral (A : Layer N i) : Layer N i where
  atSite := A.atSite
  fn _ := 1
  cont := continuous_const
  bound _ := by simp
  depends _ _ _ := rfl

lemma regular_eq {r : ℝ} (h : 0 < r) {F G H : Field N → ℂ} (x : Continuous F)
    (y : Continuous G) (d : ℝ)
    (p : ∀ U, admitted r U ≠ 0 → F U - G U = d * H U) :
    regular β k r F - regular β k r G = d * regular β k r H := by
  have c : Continuous (admitted (N:=N) r) := continuous_finsetProd _ fun a _ =>
    continuous_const.sub ((ramp_bad h).cont.comp (mark_cont _ a))
  have u {Q : Field N → ℂ} (z : Continuous Q) :
      Integrable (fun U => (density β k U * Q U) * (admitted r U:ℂ)) (prior N) :=
    (((density_continuous _ _).mul z).mul
      (Complex.continuous_ofReal.comp c)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [SiteCut.regular,SiteCut.regular,SiteCut.regular,← sub_div,← mul_div_assoc]
  apply congrArg (· / capped N β k (ramp r))
  unfold filtered
  change (∫ U, density β k U * F U * (admitted r U:ℂ) ∂prior N) -
    (∫ U, density β k U * G U * (admitted r U:ℂ) ∂prior N) =
      (d:ℂ) * (∫ U, density β k U * H U * (admitted r U:ℂ) ∂prior N)
  rw [← integral_sub (u x) (u y),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  by_cases z : admitted r U = 0
  · simp [z]
  dsimp only
  rw [← sub_mul,← mul_sub,p U z]
  ring

#print axioms clip_den
#print axioms clip_cont
#print axioms clip_le
#print axioms clip_recovers
#print axioms regular_eq

end YMCS.Torus.WilsonLoop.Time
