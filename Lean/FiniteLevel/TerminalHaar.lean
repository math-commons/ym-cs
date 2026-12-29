import LoopTimeChargeJetMean
/-!
# Compact Haar integration for the force of the whole density
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal

open MeasureTheory YMCS.Torus.WilsonLoop.Time.Charge

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [Group X] [MeasurableMul X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem haar_zero (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {u d : X → ℂ} (L : ℝ → X)
    (h : Jet (fun t x => u (L t * x)) d) : (∫ x, d x ∂μ) = 0 := by
  have t := h.mean μ
  simp_rw [integral_mul_left_eq_self (μ := μ) u] at t
  exact t.unique (hasDerivAt_const 0 _)

variable {ι : Type} [Fintype ι] {n : ℂ} {w : X → ℂ}

/-- The term b is the derivative of the real cutoff times the uncut density.
The functions on the support may be extended smoothly with a larger cutoff. -/
structure Fiber (n : ℂ) (w : X → ℂ) (ι : Type) where
  L : ι → ℝ → X
  E : ι → X → ℂ
  Δ : ι → X → ℂ
  b : ι → X → ℂ
  W : ι → X → ℂ
  dW : ι → X → ℂ
  start : ∀ i, L i 0 = 1
  den : ∀ i, Jet (fun t x => w (L i t * x))
    (fun x => w x * (Δ i x - n * E i x) + b i x)
  field : ∀ i, Jet (fun t x => W i (L i t * x)) (dW i)

namespace Fiber
variable (p : Fiber n w ι)

def term (i : ι) (x : X) :=
   (w x * (p.Δ i x - n * p.E i x) + p.b i x) * p.W i x + w x * p.dW i x

section
omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableMul X] [Fintype ι]

theorem term_jet (i : ι) :
    Jet (fun t x => w (p.L i t * x) * p.W i (p.L i t * x)) (p.term i) := by
  unfold term
  simpa only [p.start,one_mul] using (p.den i).mul (p.field i)

lemma term_cont (i : ι) : Continuous (p.term i) := by
  obtain ⟨_,D,c,_,y⟩ := p.term_jet i
  rw [← funext y]
  exact c.comp (continuous_const.prodMk continuous_id)

end

theorem total_zero (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    (∫ x, ∑ i, p.term i x ∂μ) = 0 := by
  rw [integral_finsetSum _ (fun i _ =>
    (p.term_cont i).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact Finset.sum_eq_zero (fun i _ => haar_zero μ (u := fun x => w x * p.W i x)
    (p.L i) (p.term_jet i))

end Fiber

#print axioms haar_zero
#print axioms Fiber.term_jet
#print axioms Fiber.total_zero

end YMCS.Terminal
