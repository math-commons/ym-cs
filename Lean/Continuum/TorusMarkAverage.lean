import TorusMarkDifferential
import DepthStatement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Unconditional convergence after averaging the reference-subtracted energy in the relative coupling. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
open YMCS.MarkedIntegral

variable {t u : ℝ}

lemma interval (r : Mesh 1) (k : ℤ) (a : 0 < t) (b : 0 < u) :
    (∫ x in t..u, drive r k x) = balance r k u - balance r k t := by
  have h : ∀ x ∈ Set.uIcc t u, 0 < x := fun _ e => lt_of_lt_of_le (lt_min a b) e.1
  have v : ContinuousOn (drive r k) (Set.uIcc t u) :=
    fun x e => (drive_cont r k (h x e)).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x e => differential r k (h x e)) v.intervalIntegrable

lemma balance_eq (r : Mesh 1) (k : ℤ) (h : 0 < t) :
    balance r k t = Real.log (partition t⁻¹ k r).re := by
  have e : beta t⁻¹ r.a = beta 1 r.a * t := by
    rw [beta,beta,mul_one,← div_eq_mul_inv,div_div_eq_mul_div]
    ring
  rw [subtract_log (positive_trace k) (inv_pos.mpr h),Complex.ofReal_re,Real.log_exp,
    physicalLog,referenceLog,e]
  rfl

theorem balance_limit (k : ℤ) (b : L ∈ sizes) (a : 0 < t) :
    ∃ z, Tendsto (fun r => balance r k t) (approach thermalNode L) (𝓝 z) := by
  obtain ⟨f,d,v⟩ := YMCS.Descent.unmarked k one_pos (inv_pos.mpr a)
  have h := (d.2 L b).2
  exact ⟨_,((Complex.continuous_re.continuousAt.tendsto.comp h).log
    (v L b).2.ne').congr (fun r => (balance_eq r k a).symm)⟩

theorem averaged (k : ℤ) (h : L ∈ sizes) (a : 0 < t) (b : 0 < u) :
    ∃ z, Tendsto (fun r => ∫ x in t..u, drive r k x) (approach thermalNode L) (𝓝 z) := by
  obtain ⟨_,p⟩ := balance_limit k h a
  obtain ⟨_,q⟩ := balance_limit k h b
  exact ⟨_,(q.sub p).congr fun r => (interval r k a b).symm⟩

end YMCS.Marked.Stencil
end
