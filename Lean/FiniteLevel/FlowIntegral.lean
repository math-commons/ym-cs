import FlowPurity
/-!
# The response contribution in the averaged test is a difference of endpoint purities
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

def total (k : ℤ) (n m j : ℕ) := ∫ x in (0:ℝ)..log 2, tested k n m j x

def mass (k : ℤ) (n m j : ℕ) := ∫ x in (0:ℝ)..log 2, weight k n m j x

def jump (k : ℤ) (n m j : ℕ) :=
  exp (-endpoint k n (stretch m) j) - exp (-endpoint k n m (j+1))

theorem identity (k : ℤ) (n m j : ℕ) : total k n m j = mass k n m j + jump k n m j := by
  let w := weight k n m j
  let g := contrast k n m j
  have a := weight_cont k n m j
  have y : Continuous (fun x => -(w x * g x)) := (a.mul (contrast_cont _ _ _ _)).neg
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=w) (a:=0) (b:=log 2) (fun x _ => weight_response k n m j x) (y.intervalIntegrable _ _)
  have z : tested k n m j = fun x => w x - -(w x * g x) := by
    funext x
    rw [tested,mul_add,mul_one,sub_neg_eq_add]
  rw [total,z,intervalIntegral.integral_sub (a.intervalIntegrable _ _) (y.intervalIntegrable _ _),u]
  have v : w 0 = exp (-endpoint k n (stretch m) j) := by
    unfold w weight knob
    rw [Real.exp_zero,mul_one,lower]
  have t : w (log 2) = exp (-endpoint k n m (j+1)) := by
    unfold w weight knob
    rw [Real.exp_log two_pos,mul_comm,upper]
  change mass _ _ _ _ - (w (log 2) - w 0) = _
  rw [v,t,jump]
  ring

lemma mass_lower (u : ∀ x, PeriodBand j x → exp (board k n m j x) ≤ C) :
    log 2 * C⁻¹ ≤ mass k n m j := by
  have a := intervalIntegral.integral_mono_on (f:=fun _ => C⁻¹) (g:=weight k n m j)
    (μ:=MeasureTheory.volume) span_pos.le intervalIntegrable_const
    ((weight_cont _ _ _ _).intervalIntegrable _ _) (fun x h => by
      rw [weight,Real.exp_neg]
      exact inv_anti₀ (exp_pos _) (u _ (knob_in h _)))
  simpa only [mass,intervalIntegral.integral_const,smul_eq_mul,sub_zero] using a

lemma mass_upper (p : 0 < C) (u : ∀ x, PeriodBand j x → C ≤ exp (board k n m j x)) :
    mass k n m j ≤ log 2 * C⁻¹ := by
  have a := intervalIntegral.integral_mono_on (g:=fun _ => C⁻¹) (f:=weight k n m j)
    (μ:=MeasureTheory.volume) span_pos.le ((weight_cont _ _ _ _).intervalIntegrable _ _)
    intervalIntegrable_const (fun x h => by
      rw [weight,Real.exp_neg]
      exact inv_anti₀ p (u _ (knob_in h _)))
  simpa only [mass,intervalIntegral.integral_const,smul_eq_mul,sub_zero] using a

#print axioms identity
#print axioms mass_lower
#print axioms mass_upper

end YMCS.Marked.FiniteLevel.Flow
