import ShellAveraging
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section

open scoped ENNReal

def zone := Metric.closedBall (0:Triple) 1
def weight (x : Triple) := Real.sinc ‖x‖^2

theorem positive {x : Triple} (a : x ∈ zone) : 0 < Real.sinc ‖x‖ := by
  by_cases e : x = 0
  · simp [e]
  have p := norm_pos_iff.mpr e
  have y : ‖x‖ ≤ 1 := by simpa [zone] using a
  rw [Real.sinc_of_ne_zero p.ne']
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi p (by linarith [Real.pi_gt_three])) p

theorem move_inj : Set.InjOn move zone := by
  intro x a y b e
  have h := congrArg (fun U : SU => coords U.val) e
  simp only [angular,radial,Prod.mk.injEq] at h
  have k (z) (m : z ∈ zone) : ‖z‖ ∈ Set.Icc 0 Real.pi :=
    ⟨norm_nonneg _,(show ‖z‖ ≤ 1 by simpa [zone] using m).trans (by linarith [Real.pi_gt_three])⟩
  have u := Real.strictAntiOn_cos.injOn (k x a) (k y b) h.1
  exact smul_right_injective _ (positive a).ne' (h.2.trans (by rw [u]))

lemma cont_move : Continuous move := by
  rw [continuous_induced_rng]
  simp only [Function.comp_def,cosine]
  exact (Real.continuous_cos.comp continuous_norm).smul continuous_const |>.add
    ((Real.continuous_sinc.comp continuous_norm).smul generator.continuous)

lemma cone_point (r : ℝ) (x : Triple) : cone (r,x) = point (r,move x) := by
  simp [cone,point,angular]

lemma image_strip (T : Set Triple) :
    cone '' (Set.Icc 1 2 ×ˢ T) = strip (move '' T) := by
  ext z
  constructor
  · rintro ⟨⟨r,x⟩,⟨p,h⟩,rfl⟩
    exact ⟨(r,move x),⟨p,⟨x,h,rfl⟩⟩,(cone_point _ _).symm⟩
  · rintro ⟨⟨r,U⟩,⟨p,h⟩,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (show U ∈ move '' T from h)
    exact ⟨(r,x),⟨p,hx⟩,cone_point _ _⟩

lemma cone_inj {T : Set Triple} (b : T ⊆ zone) :
    Set.InjOn cone (Set.Icc 1 2 ×ˢ T) := by
  rintro ⟨r,x⟩ ⟨p,a⟩ ⟨s,y⟩ ⟨q,d⟩ e
  rw [cone_point,cone_point] at e
  have t : (r,move x) = (s,move y) :=
    point_inj Set.univ ⟨p,Set.mem_univ _⟩ ⟨q,Set.mem_univ _⟩ e
  exact Prod.ext (show r = s from congrArg Prod.fst t) (move_inj (b a) (b d) (congrArg Prod.snd t))

lemma weight_cont : Continuous weight := (Real.continuous_sinc.comp continuous_norm).pow 2

def power := ∫⁻ r : ℝ in Set.Icc 1 2, ENNReal.ofReal (r^3) ∂volume

theorem strip_volume (ν : Measure Triple) [ν.IsAddHaarMeasure]
    {T : Set Triple} (a : MeasurableSet T) (b : T ⊆ zone) :
    (volume.prod ν) (strip (move '' T)) =
      power * ∫⁻ x in T, ENNReal.ofReal (weight x) ∂ν := by
  let L := fun p : Four => (coneMap p.1 p.2).toContinuousLinearMap
  have p (z : Four) (h : z ∈ Set.Icc 1 2 ×ˢ T) : 0 < z.1 := zero_lt_one.trans_le h.1.1
  have j (z : Four) (h : z ∈ Set.Icc 1 2 ×ˢ T) :
      HasFDerivWithinAt cone (L z) (Set.Icc 1 2 ×ˢ T) z :=
    (cone_diff (p z h) (positive (b h.2)).ne').hasFDerivWithinAt
  rw [← image_strip,← lintegral_abs_det_fderiv_eq_addHaar_image
    (volume.prod ν) (measurableSet_Icc.prod a) j (cone_inj b)]
  have eq : (∫⁻ z in Set.Icc 1 2 ×ˢ T, ENNReal.ofReal |(L z).det| ∂volume.prod ν) =
      ∫⁻ z in Set.Icc 1 2 ×ˢ T, ENNReal.ofReal (z.1^3) * ENNReal.ofReal (weight z.2)
        ∂volume.prod ν := by
    apply setLIntegral_congr_fun (measurableSet_Icc.prod a)
    intro z hz
    change ENNReal.ofReal |LinearMap.det (coneMap z.1 z.2)| = _
    have g := p z hz
    rw [cone_det g (positive (b hz.2)).ne',abs_of_nonneg (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    rfl
  rw [eq,← Measure.prod_restrict]
  exact lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal (r^3)) (by fun_prop) weight_cont.measurable.ennreal_ofReal.aemeasurable

end
end YMCS.Torus.Vacuum.Angular
