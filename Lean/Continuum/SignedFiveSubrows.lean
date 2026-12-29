import SignedFiveSlabSpace
import CloverShellOpGridLimit
/-! Count occupied slabs and keep the number of marks available in every subproblem. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

lemma occupied {x : Stack r} (c : RowAt P x n t) : x.count ≤ n := by
  induction c with
  | mark h p v => exact p
  | blank => exact le_rfl
  | glue _ _ l r => exact Nat.add_le_add l r

lemma subrows {x : Stack r} (c : RowAt P x n t) {v : Probe → ℝ} (a : ∀ g, 0 ≤ v g)
    (q : ∀ g j u, block r 2 g → 0 < j → j ≤ n → P g j u → v g ≤ exp (B*u + j*C)) :
    x.bill v ≤ exp (B*t+n*C) := by
  induction c with
  | mark h p u => exact q _ _ _ h p le_rfl u
  | blank => simp [Stack.bill]
  | @glue x y n m t u _ _ b d =>
    rw [Stack.bill,Nat.cast_add,show B*(t+u) + ((n:ℝ)+m)*C =
      (B*t+n*C)+(B*u+m*C) by ring,exp_add]
    exact mul_le_mul (b fun z j l f w g => q z j l f w (by omega))
      (d fun z j l f w g => q z j l f w (by omega)) (y.nonneg a) (exp_pos _).le

def RoomFor (r i n s : ℕ) := n*(r+1)+(1+6*i) ≤ s

lemma RoomFor.fewer (p : RoomFor r i n s) (w : j ≤ n) : RoomFor r i j s :=
  (Nat.add_le_add_right (Nat.mul_le_mul_right _ w) _).trans p

lemma RoomFor.total (p : RoomFor r i n s) {x : Stack r} (z : x.count ≤ n)
    (t : s = x.steps+1+d) : 1+6*i ≤ x.gaps+d := by
  have h := (p.fewer z)
  unfold RoomFor at h
  rw [t,x.length_total] at h
  omega

end YMCS.Marked.Shell.LocalPhase
end
