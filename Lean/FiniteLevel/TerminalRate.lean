import TerminalPath
/-!
# The path derivative reads a normalized insertion with its periodic error
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal

open MeasureTheory YMCS.Torus.WilsonLoop.Time.Charge

variable {X : Type} [TopologicalSpace X]

namespace Path
variable (p : Path X) [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
   (μ : Measure X) [IsProbabilityMeasure μ]

def residual (f : X → ℂ) (L : ℂ) (x : X) := p.ratio x - L * f x

theorem slope (r : ℝ) (L : ℂ) {f : X → ℂ}
    (h : Integrable (fun x => p.weight r x * f x) μ) :
    p.dz μ r / p.z μ r - L * mean μ (p.weight r) f =
      mean μ (p.weight r) (p.residual f L) := by
  have eq (x : X) :
      p.weight r x * p.residual f L x =
      p.weight r x * p.ratio x - L * (p.weight r x * f x) := by
    unfold residual
    ring
  have hi : Integrable (fun x => p.weight r x * p.ratio x) μ :=
    ((p.continuous r).mul p.cr).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold dz z mean
  simp_rw [eq]
  rw [integral_sub hi (h.const_mul L),integral_const_mul,sub_div,mul_div_assoc]

end Path

namespace Orders
variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Group X] [MeasurableMul X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ι : Type} [Fintype ι] {d : ℕ} {w : X → ℂ} {n : ℂ} {c : ℕ → ℂ} {D R : ℝ}
  (p : Orders μ w n ι c D R d)

omit [CompactSpace X] [BorelSpace X] [MeasurableMul X] [μ.IsMulLeftInvariant]
    [IsProbabilityMeasure μ] in
theorem start (h : 0 < d) : (∫ x, w x ∂μ) ≠ 0 ∧
    Integrable (fun x => w x * p.test 0 x) μ := by
  have e := p.valid 0 h
  refine ⟨e.nonzero,?_⟩
  have y : (fun x => w x * p.test 0 x) =
      fun x => w x * c 0 + w x * (p.fiber 0).action x +
        w x * (p.fiber 0).rest (p.test 0) (c 0) x := by
    funext x
    unfold Fiber.rest
    ring
  rw [y]
  exact ((e.weight.mul_const (c 0)).fun_add e.force).fun_add e.high

end Orders

#print axioms Path.slope
#print axioms Orders.start

end YMCS.Terminal
