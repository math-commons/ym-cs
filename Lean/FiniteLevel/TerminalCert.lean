import TerminalInterval
import TerminalTargets
/-!
# Putting the anchored interpolation on the ordinary five boxes
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal

open MeasureTheory YMCS.Marked.FiniteLevel.FiveBox

variable {F G : Logs} {h s : Shape3} {r : ℕ}

/-- Only existence at each real parameter is required for the local
primitives. The actual two density paths are fixed. -/
inductive Certified (G : Logs) (r : ℕ) (h s : Shape3) : Prop where
  | read {X Y : Type} [TopologicalSpace X] [CompactSpace X]
      [MeasurableSpace X] [BorelSpace X] [Group X] [MeasurableMul X]
      [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      [Group Y] [MeasurableMul Y]
      {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
      {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
      {p : Path X} {q : Path Y} {ι κ : Type} [Fintype ι] [Fintype κ]
      {n L : ℂ} {D R B ε γ : ℝ} {d : ℕ}
      (data : Inputs μ ν p q ι κ n L (vol s) D R B d)
      (hd : 0 < d) (hn : 2 ≤ ‖n‖) (hD : 0 ≤ D)
      (scaled : |G (h*s) - G s -
        (vol s * γ + Real.log ‖p.z μ 1‖ - Real.log ‖p.z μ 0‖)| ≤ ε)
      (base : |G h - G little -
        (γ + Real.log ‖q.z ν 1‖ - Real.log ‖q.z ν 0‖)| ≤ ε)
      (size : price n L (vol s) D R B d + (ε + |vol s| * ε) ≤ tolerance r) :
      Certified G r h s

theorem Certified.cell (a : Certified G r h s) : |cellDiff G h s| ≤ tolerance r := by
  cases a with
  | read data hd hn hD scaled base size =>
    have t := (normalized_cell data hd hn hD scaled base).trans size
    have eq : cellDiff G h s = G (h*s) - G s - vol s * (G h - G little) := by
      unfold cellDiff
      ring
    rw [eq]
    exact t

theorem fit (h : Real.exp (offset G) ≤ 3/4 * (r:ℝ))
    (a : ∀ s, Targets s → Certified G r big s ∧ Certified G r s big)
    (close : Close F G (tolerance r/16)) : Fit F r := by
  apply transfer_fit _ close
  exact ⟨h,fun s hs => ⟨(a s hs).1.cell,(a s hs).2.cell⟩⟩

#print axioms Certified.cell
#print axioms fit

end YMCS.Terminal
