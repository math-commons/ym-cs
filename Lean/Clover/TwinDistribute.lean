import TwinSpread
/-!
# The twist cost scales with string length, independently of ambient volume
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


lemma along_spread (l : ℕ+) (V : Field M) (x : Site M) (i : Axis) (h : n ≤ l.val) :
    run (spread l V) i (Cells.start l x) n = V (x,i)^n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [Axes.append,ih (by omega),pow_succ]
    exact congrArg (V (x,i)^n * ·) (on_path l V ((x,i),⟨n,h⟩))

lemma collapse (l : ℕ+) (V : Field M) :
    Forest.straight l M (spread l V) = V^l.val := by
  funext e
  rw [Pi.pow_apply]
  exact along_spread l V e.1 e.2 le_rfl

lemma spread_pow (l : ℕ+) (V : Field M) (n : ℕ) :
    spread l V ^ n = spread l (V^n) := by
  funext e
  rw [Pi.pow_apply]
  by_cases h : ∃ x, insertAt l M x = e
  · obtain ⟨x,rfl⟩ := h
    simp only [on_path,Pi.pow_apply]
  simp only [spread,Function.extend,dif_neg h,one_pow]

def distribute (l : ℕ+) (V : Field M) : (j : ℕ) → Field (Thermal.grid l M j)
  | 0 => V
  | j+1 => spread l (distribute l V j)

theorem distributed (l : ℕ+) (V : Field M) (j : ℕ) :
    project l M j (distribute l V j) = V^(l.val^j) ∧
    tax (distribute l V j) = (l.val:ℝ)^j * tax V ∧
    ∀ n : ℕ, distribute l V j ^ n = distribute l (V^n) j := by
  induction j generalizing V with
  | zero => simp [Axes.project,distribute]; exact ⟨rfl,fun _ => rfl⟩
  | succ j ih =>
    have h := ih V
    refine ⟨?_,?_,fun n => ?_⟩
    · rw [Axes.project,distribute,collapse,h.2.2,(ih _).1,← pow_mul,pow_succ']
    · change tax (spread l (distribute l V j)) = _
      rw [spread_tax,h.2.1,pow_succ',mul_assoc]
    change spread l (distribute l V j) ^ n = spread l (distribute l (V^n) j)
    rw [spread_pow,h.2.2]

#print axioms distributed

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
