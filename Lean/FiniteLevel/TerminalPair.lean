import TerminalRate
/-!
# Comparison of two common-graph derivatives with all Haar remainders
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal

open MeasureTheory Set

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [Group X] [MeasurableMul X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [Group Y] [MeasurableMul Y]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : Path X} {q : Path Y} {ι κ : Type} [Fintype ι] [Fintype κ]
  {n L : ℂ} {V D R B r : ℝ} {d : ℕ}

/-- L is the coefficient per fundamental box. The leading insertions may be
averaged over anchors, using the same constants on the two shapes. -/
structure Pair (μ : Measure X) (ν : Measure Y) (p : Path X) (q : Path Y)
    (ι κ : Type) [Fintype ι] [Fintype κ] (n L : ℂ) (V D R B : ℝ) (d : ℕ) (r : ℝ) where
  c : ℕ → ℂ
  left : Orders μ (p.weight r) n ι c D R d
  right : Orders ν (q.weight r) n κ c D R d
  large : ‖mean μ (p.weight r) (p.residual (left.test 0) (V * L))‖ ≤ B
  small : ‖mean ν (q.weight r) (q.residual (right.test 0) L)‖ ≤ B

def price (n L : ℂ) (V D R B : ℝ) (d : ℕ) :=
   ‖(V:ℂ) * L‖ * (4*D + ‖n⁻¹‖^d * (2*R)) + (B + ‖(V:ℂ)‖ * B)

theorem Pair.slope (a : Pair μ ν p q ι κ n L V D R B d r)
    (hd : 0 < d) (hn : 2 ≤ ‖n‖) (hD : 0 ≤ D) :
    ‖p.dz μ r / p.z μ r - V * (q.dz ν r / q.z ν r)‖ ≤ price n L V D R B d := by
  have x := a.large
  have y := a.small
  rw [← p.slope μ r _ (a.left.start hd).2] at x
  rw [← q.slope ν r _ (a.right.start hd).2] at y
  have eq (u v s t : ℂ) : u - V * v =
      V * L * (s - t) + ((u - V * L * s) - V * (v - L * t)) := by ring
  rw [eq _ _ (mean μ (p.weight r) (a.left.test 0)) (mean ν (q.weight r) (a.right.test 0))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans
    (add_le_add x ?_)))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (a.left.comparison a.right hn hD) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left y (norm_nonneg _)

#print axioms Pair.slope

end YMCS.Terminal
