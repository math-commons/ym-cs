import TorusStressEnvelope
/-! Even a sparse sequence of late time upper bounds detects every strict scalar excitation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}

def Late (f : ℝ → ℝ) (μ : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∃ᶠ t : ℝ in atTop, contrast f t ≤ C * exp (-μ*t)

lemma signal_floor (h : HeatList f X) (e : Excited X j) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, 1 ≤ t → c * exp (-jump X j * t) ≤ contrast f t := by
  have a := sub_pos.mpr (unit_lt h e)
  have m := mass_pos h one_pos
  exact ⟨_,div_pos (pow_pos a _) (mul_pos (by norm_num) m),fun _ => lower_contrast h e⟩

lemma exp_obstruction (a : x < μ) (r : 0 < c) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * exp (-μ*t) < c * exp (-x*t) := by
  have u : Tendsto (fun t : ℝ => (μ-x)*t) atTop atTop :=
    tendsto_id.const_mul_atTop (sub_pos.mpr a)
  filter_upwards [(Real.tendsto_exp_atTop.comp u).eventually (eventually_gt_atTop (C/c))]
    with t q
  change C/c < exp ((μ-x)*t) at q
  rw [div_lt_iff₀' r] at q
  refine (mul_lt_mul_of_pos_right q (exp_pos _)).trans_eq ?_
  rw [mul_assoc,← exp_add]
  ring_nf

theorem beyond_iff (h : HeatList f X) : Beyond X μ ↔ Late f μ := by
  constructor
  · intro d
    have m := mass_pos h one_pos
    refine ⟨heatMass f X 1 ^2 * exp μ,by positivity,?_⟩
    exact ((eventually_ge_atTop (1:ℝ)).mono fun _ p => upper_contrast h d p).frequently
  rintro ⟨C,_,a⟩ j e
  obtain ⟨c,r,b⟩ := signal_floor h e
  by_contra! v
  obtain ⟨t,y,p,g⟩ := (a.and_eventually ((eventually_ge_atTop (1:ℝ)).and
    (exp_obstruction v r C))).exists
  exact g.not_ge ((b t p).trans y)

end YMCS.Marked.Stress
end
