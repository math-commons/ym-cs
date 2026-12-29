import TwinMaximum
/-!
# Only a polynomial price in terminal coupling and link count
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

open Prediction


def loadN (M : Shape) (β : ℝ) := β * (Fintype.card (SlotE M):ℝ) * π^2

lemma choice (M : Shape) (hb : 0 ≤ β) : ∃ r : ℕ, 0 < r ∧
    penalty M β r ≤ 2 * (loadN M β + 2) * exp 1 := by
  let x := loadN M β
  let r := ⌈√(x+1)⌉₊
  have a : 0 ≤ x := by unfold x loadN; positivity
  have p : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have e : x + 1 ≤ (r:ℝ)^2 := by
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ x+1)] using
      pow_le_pow_left₀ (by positivity) (Nat.le_ceil (√(x+1))) 2
  have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (x+1))
  have y : charge M β r ≤ 1 :=
    (div_le_one (by positivity : 0 < (r:ℝ)^2)).mpr (by change x ≤ _; linarith only [e])
  refine ⟨r,p,mul_le_mul ?_ (Real.exp_le_exp.mpr y) (exp_pos _).le (by change 0 ≤ 2*(x+2); positivity)⟩
  have f : (r:ℝ)^2 ≤ (√(x+1)+1)^2 := pow_le_pow_left₀ (by positivity) h.le 2
  change (r:ℝ)^2 ≤ 2*(x+2)
  nlinarith only [f,sq_nonneg (√(x+1)-1),Real.sq_sqrt (by positivity : 0 ≤ x+1)]

#print axioms choice

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
