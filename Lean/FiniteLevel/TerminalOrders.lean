import TerminalRepeat
/-!
# From integrated primitives through arbitrary fixed order to the bracket estimate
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

variable {ι : Type} [Fintype ι] {n c : ℂ} {f g w : X → ℂ}

variable {C : ℕ → ℂ} {d : ℕ} {D R : ℝ}

structure Orders (μ : Measure X) (w : X → ℂ) (n : ℂ) (ι : Type) [Fintype ι]
    (C : ℕ → ℂ) (D R : ℝ) (d : ℕ) where
  test : ℕ → X → ℂ
  fiber : ℕ → Fiber n w ι
  valid : ∀ i, i < d → (fiber i).Valid μ (test i) (test (i+1)) (C i)
  insertion : ∀ i, i < d → ‖mean μ w ((fiber i).rest (test i) (C i))‖ ≤ D/2
  periodic : ∀ i, i < d → ‖mean μ w ((fiber i).winding (test (i+1)))‖ ≤ D/2
  faces : ∀ i, i < d → ‖(fiber i).face μ‖ ≤ D/2
  last : ‖mean μ w (test d)‖ ≤ R

namespace Orders
variable (p : Orders μ w n ι C D R d)

def moments (i : ℕ) := mean μ w (p.test i)

theorem steps (hn : 2 ≤ ‖n‖) : Steps n C p.moments D d := by
  have hn' : n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hn)
  have k : ‖n⁻¹‖ ≤ 1/2 := by
    rw [norm_inv,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn
  intro i hi
  have h := (p.fiber i).relation μ _ _ _ hn' (p.valid i hi)
  unfold moments
  rw [h,add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (p.insertion i hi)
    (mul_le_mul k ((norm_add_le _ _).trans
      (add_le_add (p.periodic i hi) (p.faces i hi))) (norm_nonneg _) (by norm_num))).trans ?_
  linarith

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [Group Y] [MeasurableMul Y]
  {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {κ : Type} [Fintype κ] {v : Y → ℂ}

theorem comparison (q : Orders ν v n κ C D R d)
    (hn : 2 ≤ ‖n‖) (hD : 0 ≤ D) :
    ‖mean μ w (p.test 0) - mean ν v (q.test 0)‖ ≤ 4*D + ‖n⁻¹‖^d * (2*R) :=
  pair_readings (p.steps hn) (q.steps hn) hn hD p.last q.last

end Orders

#print axioms Orders.steps
#print axioms Orders.comparison

end YMCS.Terminal
