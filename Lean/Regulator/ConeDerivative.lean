import DoubleColumn
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section


def radial (x : Triple) : Four :=
  (Real.cos ‖x‖,Real.sinc ‖x‖ • x)

def cone (p : Four) : Four := p.1 • radial p.2

def coneMap (r : ℝ) (x : Triple) : Four →ₗ[ℝ] Four :=
  let s := Real.sinc ‖x‖
  let c := Real.cos ‖x‖
  (stretch (r*s)).comp
    (1 + (writeTwo x c (-r*s) (1/r) ((c-s)/(‖x‖^2*s))).comp (readTwo x))

lemma sinc_id (d : ℝ) : Real.sinc d * d = Real.sin d := by
  by_cases h : d = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h,div_mul_cancel₀ _ h]

lemma circle (d : ℝ) : Real.cos d^2 + Real.sinc d^2*d^2 = 1 := by
  rw [← mul_pow,sinc_id,Real.cos_sq_add_sin_sq]

theorem cone_det {r : ℝ} {x : Triple} (p : 0 < r) (h : Real.sinc ‖x‖ ≠ 0) :
    LinearMap.det (coneMap r x) = r^3 * Real.sinc ‖x‖^2 := by
  rw [coneMap,LinearMap.det_comp,stretch_det,project_two]
  by_cases e : x = 0
  · simp [e]
  have g := norm_pos_iff.mpr e
  have j := circle ‖x‖
  field_simp
  nlinarith only [j]

theorem cone_apply {r : ℝ} {x : Triple} (p : 0 < r) (h : Real.sinc ‖x‖ ≠ 0)
    (z : Four) :
    coneMap r x z =
      (z.1*Real.cos ‖x‖ - r*Real.sinc ‖x‖*inner ℝ x z.2,
       (r*Real.sinc ‖x‖) • z.2 +
         (z.1*Real.sinc ‖x‖ + r*((Real.cos ‖x‖-Real.sinc ‖x‖)/‖x‖^2)*inner ℝ x z.2) • x) := by
  simp [coneMap,stretch,readTwo,writeTwo,smul_add,smul_smul]
  constructor
  · ring
  · congr 2
    by_cases e : x = 0
    · simp [e,p.ne']
    have g := norm_pos_iff.mpr e
    field_simp

end
end YMCS.Torus.Vacuum.Angular
