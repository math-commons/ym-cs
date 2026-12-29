import CloverShellOpAdmit
/-! Decorate each nonempty portion with its number of marks and the sum of its test costs. Empty intervals have neither. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

inductive RowAt (P : Probe → ℕ → ℝ → Prop) : Stack r → ℕ → ℝ → Prop
  | mark {f : Probe} (h : block r 2 f) {m : ℕ} {t : ℝ}
      (p : 0 < m) (v : P f m t) : RowAt P (.mark f h) m t
  | blank (d : ℕ) : RowAt P (.blank d) 0 0
  | glue {x y : Stack r} {n m : ℕ} {t u : ℝ} (a : RowAt P x n t) (b : RowAt P y m u) :
      RowAt P (.glue x y) (n+m) (t+u)

def Layer (r i s : ℕ) (P : Probe → ℕ → ℝ → Prop) (f : Probe) (n : ℕ) (t : ℝ) :=
  ∃ x : Stack r, s = x.steps+1+2*i ∧ f = x.probeAt ∧ RowAt P x n t

lemma RowAt.bill {x : Stack r} (c : RowAt P x n t) {w : Probe → ℝ} (a : ∀ g, 0 ≤ w g)
    (q : ∀ g m u, block r 2 g → 0 < m → P g m u → w g ≤ Real.exp (B*u + m*C)) :
    x.bill w ≤ Real.exp (B*t + n*C) := by
  induction c with
  | mark h p v => exact q _ _ _ h p v
  | blank => simp [Stack.bill]
  | @glue x y n m t u _ _ b d =>
    rw [Stack.bill,Nat.cast_add,show B*(t+u) + ((n:ℝ)+m)*C =
      (B*t+n*C)+(B*u+m*C) by ring,Real.exp_add]
    exact mul_le_mul b d (y.nonneg a) (Real.exp_pos _).le

end Unpaired

end YMCS.Marked.Shell
end
