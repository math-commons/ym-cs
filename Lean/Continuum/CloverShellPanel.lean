import CloverShellHolder
/-! On an aligned cube one normalized insertion is bounded by the full alternating row raised to the reciprocal multiplicity. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open YMCS.StripPrice YMCS.StripPrice.Cut
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open Torus.Bridge.Chart
variable {i r j : ℕ} {f : Probe}

def board (r i : ℕ) := dim (span r i) (span r i) (span r i)
def fraction (β : ℝ) (k : ℤ) (j r i : ℕ) (f : Probe) :=
  raw β k j (query (board r i) f) / partition β k j (board r i)

lemma fraction_nn (p : 0 ≤ β) (k : ℤ) (j r i : ℕ) (f : Probe) :
    0 ≤ fraction β k j r i f :=
  div_nonneg (raw_nonneg p _ _ _) (raw_nonneg p _ _ _)

lemma span_large (r : ℕ) (h : 0 < i) : 2*(r+1) ≤ span r i :=
  Nat.mul_le_mul_right _ (show 2 ≤ 2*i by omega)

theorem alternate (p : 0 ≤ β) (k : ℤ) (j : ℕ) (h : 0 < i) (z : block r 2 f) :
    fraction β k j r i f ^ (2*i) ≤ fraction β k j r i (expand r 2 i f) := by
  obtain ⟨T⟩ := system p k j r
  have e := T.occupied (span r i) (span r i) (span_large r h) z
  rw [units_span] at e
  obtain ⟨A,x,y⟩ := e
  have q := raw_nonneg p k j (query (board r i) f)
  rcases q.eq_or_lt with a|a
  · refine le_trans (le_of_eq ?_) (fraction_nn p _ _ _ _ _)
    rw [fraction,← a,zero_div,zero_pow (by omega : 2*i ≠ 0)]
  have t := repeated (W:=T.W) h a x
  rw [y i h,← units_span r i,T.eq,ticks_units] at t
  exact t

end YMCS.Marked.Shell
end
