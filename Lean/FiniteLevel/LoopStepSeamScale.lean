import LoopStepSeamWord
/-!
# Recover the mixed contact coefficient with a moving overlap length and a complex remnant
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

namespace Step
open Reference Vacuum.Forest

namespace Sewing
open Real

def charge (z P : ℝ) := 3*z*P/(4*Real.pi)
def factor (z P : ℝ) := Real.exp (-(3*z*P))

lemma exact_scale {n t : ℝ} (p : 0 < n) (q : 0 < t) (z P L g : ℝ) :
    (t/n)^charge z (2*L) * n^charge z P =
      factor z (L*(g - Real.log t/(2*Real.pi))) * (n^charge z (P-2*L) * Real.exp (3*z*L*g)) := by
  simp only [Real.rpow_def_of_pos (div_pos q p),Real.rpow_def_of_pos p,
    Real.log_div q.ne' p.ne',factor,charge,← Real.exp_add]
  congr 1
  ring

theorem recover {α : Type*} {f : Filter α}
    {B : α → ℂ} {t n d P L : α → ℝ} {z v s : ℝ} {x : ℂ}
    (p : ∀ᶠ i in f, 0 < n i) (a : ∀ᶠ i in f, 0 < t i)
    (h : Tendsto L f (𝓝 s))
    (q : Tendsto (fun i => d i - Real.log (t i)/(2*Real.pi)) f (𝓝 v))
    (r : Tendsto (fun i => ((n i^charge z (P i-2*L i) *
        Real.exp (3*z*L i*d i):ℝ):ℂ) * B i) f (𝓝 x)) :
    Tendsto (fun i => (((t i/n i)^charge z (2*L i) * n i^charge z (P i):ℝ):ℂ)*B i)
      f (𝓝 ((factor z (s*v):ℂ)*x)) := by
  have k := (((h.mul q).const_mul (3*z)).neg.rexp)
  refine (((Complex.continuous_ofReal.tendsto _).comp k).mul r).congr' ?_
  filter_upwards [p,a] with i w j
  rw [exact_scale w j _ _ _ (d i)]
  simp only [Function.comp_apply,Complex.ofReal_mul,factor,mul_assoc]

end Sewing

end Step

#print axioms Step.Sewing.exact_scale
#print axioms Step.Sewing.recover

end YMCS.Torus.WilsonLoop.Time
