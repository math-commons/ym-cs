import TerminalLog
/-!
# Differentiating a complex density along the real interpolation
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal

open MeasureTheory YMCS.Torus.WilsonLoop.Time.Charge

variable {X : Type} [TopologicalSpace X]

structure Path (X : Type) [TopologicalSpace X] where
  initial : X → ℂ
  ratio : X → ℂ
  ci : Continuous initial
  cr : Continuous ratio

namespace Path
variable (p : Path X)

def weight (r : ℝ) (x : X) := p.initial x * Complex.exp (r * p.ratio x)

lemma continuous (r : ℝ) : Continuous (p.weight r) :=
  p.ci.mul (continuous_const.mul p.cr).cexp

lemma jet (r : ℝ) : Jet (fun t : ℝ => p.weight (t+r))
    (fun x => p.weight r x * p.ratio x) := by
  have h : Continuous (fun a : ℝ × X => p.weight (a.1+r) a.2) :=
    (p.ci.comp continuous_snd).mul
      (((Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)).mul (p.cr.comp continuous_snd)).cexp)
  refine ⟨h,fun t x => p.weight (t+r) x * p.ratio x,
    h.mul (p.cr.comp continuous_snd),?_,by simp⟩
  intro s x
  have hs := ((((hasDerivAt_id' s).add_const r).ofReal_comp.mul_const (p.ratio x)).cexp).const_mul
    (p.initial x)
  simpa only [Complex.ofReal_one,one_mul,weight,mul_assoc] using hs

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
   (μ : Measure X) [IsProbabilityMeasure μ]

def z (r : ℝ) := ∫ x, p.weight r x ∂μ
def dz (r : ℝ) := ∫ x, p.weight r x * p.ratio x ∂μ

theorem deriv (r : ℝ) : HasDerivAt (p.z μ) (p.dz μ r) r := by
  have W : HasDerivAt (fun t => p.z μ (t+r)) (p.dz μ r) (r-r) := by
    rw [sub_self]
    exact (p.jet r).mean μ
  simpa using W.comp_sub_const r r

end Path

#print axioms Path.jet
#print axioms Path.deriv

end YMCS.Terminal
