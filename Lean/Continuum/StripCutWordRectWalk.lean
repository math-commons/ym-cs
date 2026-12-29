import StripCutWordBandApplication
/-! Spatial Wilson segments on the periodic lattice, including the exact gauge transformation at their two endpoints. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Rectangle
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open scoped Classical
variable {N : Shape} {A B : ℕ} {g : ℝ} {k : ℤ}

def advance (a : Fin 2) (n : ℕ) (x : Base N) : Base N := (Plane.δ a)^[n] x

def walk (X : Links N) (a : Fin 2) (x : Base N) : ℕ → SU
  | 0 => 1
  | n+1 => walk X a x n * X (advance a n x,a)

lemma advance_comm (x : Base N) (m n : ℕ) :
    advance 0 m (advance 1 n x) = advance 1 n (advance 0 m x) := by
  have p : Function.Commute (Plane.δ (N := N) 0) (Plane.δ 1) := by
    intro y
    rfl
  exact ((p.iterate_left m).iterate_right n) x

lemma walk_cont (a : Fin 2) (x : Base N) (n : ℕ) :
    Continuous (fun X => walk X a x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n h => exact h.mul (continuous_apply _)

theorem walk_gauge (X : Links N) (a : Fin 2) (x : Base N) (n : ℕ) (G : Line N) :
    walk (Bridge.rotate src dst G X) a x n =
      G x * walk X a x n * (G (advance a n x))⁻¹ := by
  induction n with
  | zero => simp [walk,advance]
  | succ n h =>
    rw [walk,h,walk]
    simp [Bridge.rotate,src,dst,advance,Function.iterate_succ_apply',mul_assoc]

lemma walk_local {X Y : Links N} (a : Fin 2) (x : Base N) (n : ℕ)
    (h : ∀ i < n, X (advance a i x,a) = Y (advance a i x,a)) :
    walk X a x n = walk Y a x n := by
  induction n with
  | zero => rfl
  | succ n p =>
    rw [walk,walk,p (fun i u => h i (Nat.lt_succ_of_lt u)),h n (Nat.lt_succ_self _)]

end Rectangle

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
