import SignedFiveUnit
/-! A uniform variation estimate on every finite local measurement. -/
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


variable {ι : Type} [Fintype ι] {f : ι → Field N → ℂ}

/-- This includes arbitrary finite measurable partitions, as well as randomized readouts. -/
structure Measurement (r : ℕ) (f : ι → Field N → ℂ) : Prop where
  labs : ∀ j, Box r (f j)
  total : ∀ U, ∑ j, f j U = 1
  budget : ∀ U, ∑ j, ‖f j U‖ ≤ 1

def align (z : ℂ) := conj z / (‖z‖ : ℂ)

lemma align_bound (z : ℂ) : ‖align z‖ ≤ 1 := by
  rw [align,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

lemma align_mul (z : ℂ) : align z * z = (‖z‖ : ℂ) := by
  by_cases e : z = 0
  · simp [e]
  rw [align,div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (by exact_mod_cast (norm_pos_iff.mpr e).ne')]

def combine (c : ι → ℂ) (f : ι → Field N → ℂ) (U : Field N) :=
  ∑ j, c j * f j U

lemma Measurement.combine_box (h : Measurement r f) {c : ι → ℂ}
    (b : ∀ j, ‖c j‖ ≤ 1) : Box r (combine c f) := by
  refine ⟨Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (h.labs j).meas,?_,?_⟩
  · intro U
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun j _ => ?_) (h.budget U))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (b j)
  intro U V e
  exact sum_congr rfl fun j _ => congrArg (c j * ·) ((h.labs j).localize _ _ e)

lemma Measurement.linear (h : Measurement r f) (β : ℝ) (k : ℤ) (c : ι → ℂ) :
    expectation β k (combine c f) = ∑ j, c j * expectation β k (f j) := by
  have t : (fun U => density β k U * combine c f U) = fun U =>
      ∑ j, c j * (density β k U * f j U) := by
    funext U
    rw [combine,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  rw [expectation,t,integral_finsetSum _ (fun j _ =>
    (integ β k (h.labs j).meas (h.labs j).small).const_mul (c j)),Finset.sum_div]
  simp only [expectation,integral_const_mul,mul_div_assoc]

lemma Measurement.normal (h : Measurement r f) (g : 0 ≤ β) (k : ℤ) :
    ∑ j, expectation β k (f j) = 1 := by
  have q := h.linear β k (fun _ => 1)
  simp only [one_mul] at q
  rw [← q,expectation]
  simp only [combine,one_mul,h.total,mul_one]
  exact div_self (norm_pos_iff.mp (zpos g k N))

lemma Measurement.align_norm (h : Measurement r f) (β : ℝ) (k : ℤ) :
    ‖expectation β k (combine (fun j => align (expectation β k (f j))) f)‖ =
      ∑ j, ‖expectation β k (f j)‖ := by
  rw [h.linear]
  simp only [align_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg
    (Finset.sum_nonneg (fun j _ => norm_nonneg (expectation β k (f j))))]

theorem variation (k : ℤ) (h : L ∈ sizes) {w : Mesh 1 → ℕ} (a : narrow L w)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Even (o.sides 2).val →
      ∀ (ι : Type) [Fintype ι] (f : ι → Field o.sides → ℂ), Measurement (w o) f →
        ∑ j, ‖expectation (beta 1 o.a) k (f j)‖ ≤ 1 + ε := by
  filter_upwards [complex_unit k h a e] with o t y I _ f b
  rw [← b.align_norm]
  exact t y _ (b.combine_box (fun _ => align_bound _))

end YMCS.Marked.Shell.LocalPhase
end
