import CloverPositive
import SU5TransferError
/-! Cauchy–Schwarz for bounded measurable complex insertions in a link half. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge.Plane
open scoped ComplexOrder

lemma integ (β : ℝ) (k : ℤ) (f : Measurable F) (h : ∀ U, ‖F U‖ ≤ 1) :
    Integrable (fun U => density β k U * F U) (prior N) := by
  refine (density_integrable β k).norm.mono'
    (((density_continuous β k).measurable.mul f).aestronglyMeasurable) ?_
  refine .of_forall fun U => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h U)

lemma reflect_cont : Continuous (reflectField (N := N)) := by
  apply continuous_pi
  rintro ⟨x,i⟩
  by_cases h : i = 2
  · subst i
    simp only [LinkRP.time]
    fun_prop
  simp only [LinkRP.space _ _ h]
  fun_prop

lemma reflect_expect (β : ℝ) (k : ℤ) (f : Measurable F) :
    expectation β k (fun U => conj (F (reflectField U))) = conj (expectation β k F) := by
  have m : MeasurePreserving (reflectField (N := N)) (prior N) (prior N) :=
    (Half.rotate_law 2).comp Reversal.law
  have d (U : Field N) : density β (-k) (reflectField U) = density β k U :=
    (Half.density_mirror 2 _ β (-k)).trans (Reversal.density_rev U β k)
  have z : Z N β (-k) = Z N β k := by
    unfold Z
    conv_lhs => rw [← m.map_eq]
    rw [integral_map m.measurable.aemeasurable]
    · simp only [d]
    rw [m.map_eq]
    exact (density_continuous β (-k)).aestronglyMeasurable
  change _ = star (expectation β k F)
  rw [Reversal.conjugate_expectation,expectation,expectation,z]
  have a : (∫ U : Field N, density β (-k) U * star (F U) ∂prior N) =
      ∫ U, density β k U * star (F (reflectField U)) ∂prior N := by
    conv_lhs => rw [← m.map_eq]
    rw [integral_map m.measurable.aemeasurable]
    · simp only [d]
    rw [m.map_eq]
    exact ((density_continuous β (-k)).measurable.mul (continuous_star.measurable.comp f)).aestronglyMeasurable
  rw [a]
  rfl

lemma subtract_mean {z : ℂ} (nz : Z N β k ≠ 0) (hz : z = expectation β k F)
    (a : Integrable (fun U => density β k U * F U) (prior N))
    (b : Integrable (fun U => density β k U * G U) (prior N))
    (c : Integrable (fun U => density β k U * (F U * G U)) (prior N)) :
    expectation β k (fun U => (F U - z) * (G U - conj z)) =
      expectation β k (fun U => F U * G U) - z * expectation β k G := by
  have h := density_integrable (N := N) β k
  have t : (fun U => density β k U * ((F U - z) * (G U - conj z))) =
      fun U => density β k U * (F U * G U) - z * (density β k U * G U) -
        (density β k U * F U - z * density β k U) * conj z := by
    funext U
    ring
  rw [expectation,t,integral_sub (c.sub' (b.const_mul z)) ((a.sub' (h.const_mul z)).mul_const _),
    integral_sub c (b.const_mul z),integral_mul_const,integral_sub a (h.const_mul z),
    integral_const_mul,integral_const_mul]
  have w : (∫ U, density β k U * F U ∂prior N) = z * Z N β k :=
    (div_eq_iff nz).mp hz.symm
  rw [w]
  change (_ - _ - (z * Z N β k - z * Z N β k) * _) / _ = _
  rw [sub_self,zero_mul,sub_zero]
  rw [sub_div,expectation,expectation,mul_div_assoc]

lemma reflected_square (e : (N 2).val = m+1+m+1) (p : 0 ≤ β) (k : ℤ)
    (f : Measurable F) (h : ∀ U, ‖F U‖ ≤ 1) (s : ∀ U, F (LinkRP.fill (early e U)) = F U) :
    ‖expectation β k F‖^2 ≤ ‖expectation β k (fun U => F U * conj (F (reflectField U)))‖ := by
  let z := expectation β k F
  let G := fun U => conj (F (reflectField U))
  have j : Measurable G := continuous_star.measurable.comp (f.comp reflect_cont.measurable)
  have q (U : Field N) : ‖G U‖ ≤ 1 := by simpa only [G,RCLike.norm_conj] using h (reflectField U)
  have b := link_rp e p k (c := 1+‖z‖)
    ((f.comp LinkRP.fill_cont.measurable).sub (measurable_const (a := z)))
    (fun a => (norm_sub_le _ _).trans (add_le_add (h _) le_rfl))
  have a : 0 ≤ expectation β k (fun U => (F U - z) * (G U - conj z)) := by
    unfold expectation
    apply divide _ N p
    simpa only [G,Pi.sub_apply,Function.comp_apply,← patch_reflection e,s,mul_assoc,map_sub] using b
  have nz := norm_pos_iff.mp (zpos p k N)
  rw [subtract_mean nz rfl (integ _ _ f h) (integ _ _ j q)
    (integ _ _ (f.mul j) (fun U => by
      rw [norm_mul]; exact mul_le_one₀ (h U) (norm_nonneg _) (q U))),
    show expectation β k G = conj z from reflect_expect β k f,
    Complex.mul_conj,Complex.normSq_eq_norm_sq] at a
  exact le_trans (by simpa only [Complex.ofReal_re,z] using
    (Complex.le_def.mp (sub_nonneg.mp a)).1) (Complex.re_le_norm _)

end YMCS.Marked.Shell.LocalPhase
end
