import CloverShellPanel
/-! An aligned cube chessboard inequality at arbitrary integer multiplicity along each of three axes, with no loss of partition functions. -/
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

lemma turn_one (β : ℝ) (k : ℤ) (j r i : ℕ) (f : Probe) :
    fraction β k j r i f = fraction β k j r i (relabel first f) :=
  congrArg (· / partition β k j (board r i)) (switch_first (β:=β) (K:=k) (j:=j)
    (span r i) (span r i) (span r i) f)

lemma turn_two (β : ℝ) (k : ℤ) (j r i : ℕ) (f : Probe) :
    fraction β k j r i f = fraction β k j r i (relabel second f) :=
  congrArg (· / partition β k j (board r i)) (switch_second (β:=β) (K:=k) (j:=j)
    (span r i) (span r i) (span r i) f)

lemma alternate_zero (p : 0 ≤ β) (k : ℤ) (j : ℕ) (h : 0 < i) (z : block r 0 f) :
    fraction β k j r i f ^ (2*i) ≤ fraction β k j r i (expand r 0 i f) := by
  rw [turn_one _ _ _ _ _ f,turn_one _ _ _ _ _ (expand _ _ _ _),rename_expand]
  exact alternate p k j h (z.rename first)

lemma alternate_one (p : 0 ≤ β) (k : ℤ) (j : ℕ) (h : 0 < i) (z : block r 1 f) :
    fraction β k j r i f ^ (2*i) ≤ fraction β k j r i (expand r 1 i f) := by
  rw [turn_two _ _ _ _ _ f,turn_two _ _ _ _ _ (expand _ _ _ _),rename_expand]
  exact alternate p k j h (z.rename second)

def fill (r i : ℕ) (f : Probe) := expand r 2 i (expand r 0 i (expand r 1 i f))

theorem chess (p : 0 ≤ β) (k : ℤ) (j : ℕ) (h : 0 < i) (z : ∀ d, block r d f) :
    fraction β k j r i f ^ ((2*i)^3) ≤ fraction β k j r i (fill r i f) := by
  have t := alternate_one p k j h (z 1)
  have u := alternate_zero p k j h ((z 0).next (by decide : (1 : Axis) ≠ 0) i)
  have v := alternate p k j h (((z 2).next (by decide : (1 : Axis) ≠ 2) i).next
    (by decide : (0 : Axis) ≠ 2) i)
  rw [show (2*i)^3 = (2*i)*(2*i)*(2*i) by ring,
    pow_mul _ (2*i*(2*i)) (2*i),pow_mul _ (2*i) (2*i)]
  have y := (pow_le_pow_left₀ (pow_nonneg (fraction_nn p _ _ _ _ _) _) t (2*i)).trans u
  exact (pow_le_pow_left₀ (pow_nonneg (pow_nonneg (fraction_nn p _ _ _ _ _) _) _) y (2*i)).trans v

end YMCS.Marked.Shell
end
