import Triple
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs

structure Window {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (ν : Measure X) (S : Set X) : Prop where
  compact : IsCompact S
  full : ∀ᵐ x ∂ν, x ∈ S

def part {X : Type} [MeasurableSpace X] (ν : Measure X) (f : X → ℝ) :=
  ∫ x, exp (f x) ∂ν
def avg {X : Type} [MeasurableSpace X] (ν : Measure X) (f h : X → ℝ) :=
  (∫ x, h x * exp (f x) ∂ν) / part ν f

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {S : Set X}
    {f h g : X → ℝ}

namespace Window
variable (w : Window ν S)
include w
lemma int (c : Continuous h) : Integrable h ν := by
  obtain ⟨M,b⟩ := w.compact.bddAbove_image c.norm.continuousOn
  exact Integrable.of_bound c.aestronglyMeasurable M
    (w.full.mono fun x hx => b (Set.mem_image_of_mem _ hx))

lemma pos (c : Continuous f) : 0 < part ν f :=
  integral_exp_pos (w.int c.rexp)

lemma cont {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [LocallyCompactSpace Y]
    {F : Y → X → ℝ} (c : Continuous F.uncurry) :
    Continuous (fun y => ∫ x, F y x ∂ν) := by
  have e := continuous_parametric_integral_of_continuous (μ := ν) c w.compact
  rwa [Measure.restrict_eq_self_of_ae_mem w.full] at e

lemma const (c : Continuous f) (a : ℝ) : avg ν f (fun _ => a) = a := by
  rw [avg,integral_const_mul]
  exact mul_div_cancel_right₀ a (w.pos c).ne'

lemma mono (c : Continuous f) (d : Continuous h) (e : Continuous g)
    (p : ∀ x ∈ S, h x ≤ g x) : avg ν f h ≤ avg ν f g :=
  div_le_div_of_nonneg_right
    (integral_mono_ae (w.int (d.mul c.rexp)) (w.int (e.mul c.rexp))
      (w.full.mono fun x hx => mul_le_mul_of_nonneg_right (p x hx) (exp_pos _).le))
    (w.pos c).le

lemma abs (c : Continuous f) (_d : Continuous h) :
    |avg ν f h| ≤ avg ν f (fun x => |h x|) := by
  rw [avg,abs_div,abs_of_pos (w.pos c)]
  apply div_le_div_of_nonneg_right _ (w.pos c).le
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)] using
    norm_integral_le_integral_norm (μ := ν) (fun x => h x * exp (f x))

lemma sub (c : Continuous f) (d : Continuous h) (e : Continuous g) :
    avg ν f (fun x => h x - g x) = avg ν f h - avg ν f g := by
  simp only [avg,sub_mul,← sub_div]
  congr 1
  apply integral_sub (w.int (d.mul c.rexp)) (w.int (e.mul c.rexp))

lemma sum {I : Type} (s : Finset I) (c : Continuous f) {H : I → X → ℝ}
    (d : ∀ i, Continuous (H i)) :
    avg ν f (fun x => ∑ i ∈ s, H i x) = ∑ i ∈ s, avg ν f (H i) := by
  simp only [avg,Finset.sum_mul,← Finset.sum_div]
  congr 1
  apply integral_finsetSum
  exact fun i _ => w.int ((d i).mul c.rexp)
end Window

omit [TopologicalSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure ν] in
lemma avg_mul (ν : Measure X) (f h : X → ℝ) (a : ℝ) :
    avg ν f (fun x => a * h x) = a * avg ν f h := by
  simp only [avg,mul_assoc,integral_const_mul,mul_div_assoc]

end YMCS.Gibbs
end
