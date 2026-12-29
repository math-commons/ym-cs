import TerminalPair
/-!
# A common-graph interpolation bound from normalized local insertions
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

abbrev Inputs (μ : Measure X) (ν : Measure Y) (p : Path X) (q : Path Y)
    (ι κ : Type) [Fintype ι] [Fintype κ] (n L : ℂ) (V D R B : ℝ) (d : ℕ) :=
  ∀ s ∈ Icc (0:ℝ) 1, Nonempty (Pair μ ν p q ι κ n L V D R B d s)

theorem through_interval (a : Inputs μ ν p q ι κ n L V D R B d)
    (hd : 0 < d) (hn : 2 ≤ ‖n‖) (hD : 0 ≤ D) :
    |logDiff (p.z μ) (q.z ν) V 1 - logDiff (p.z μ) (q.z ν) V 0| ≤
      price n L V D R B d := by
  apply log_interval (fun x _ => p.deriv μ x) (fun x _ => q.deriv ν x)
  · intro x hx
    exact ((a x hx).some.left.start hd).1
  · intro x hx
    exact ((a x hx).some.right.start hd).1
  intro x hx
  exact (a x hx).some.slope hd hn hD

/-- A single budget for the four identity scalars and absolute tails after
removal of their common extensive terms. -/
theorem normalized_cell {U W γ ε : ℝ}
    (a : Inputs μ ν p q ι κ n L V D R B d)
    (hd : 0 < d) (hn : 2 ≤ ‖n‖) (hD : 0 ≤ D)
    (hu : |U - (V * γ + Real.log ‖p.z μ 1‖ - Real.log ‖p.z μ 0‖)| ≤ ε)
    (hw : |W - (γ + Real.log ‖q.z ν 1‖ - Real.log ‖q.z ν 0‖)| ≤ ε) :
    |U - V * W| ≤ price n L V D R B d + (ε + |V| * ε) := by
  have x := through_interval a hd hn hD
  have y := (abs_sub _ _).trans (add_le_add hu
    ((abs_mul V _).trans_le (mul_le_mul_of_nonneg_left hw (abs_nonneg V))))
  have z := (abs_add_le _ _).trans (add_le_add x y)
  unfold logDiff at z
  rw [abs_le] at z ⊢
  constructor <;> linarith only [z.1,z.2]

#print axioms through_interval
#print axioms normalized_cell

end YMCS.Terminal
