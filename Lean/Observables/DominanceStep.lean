import DominanceOctet

/-!
# A single increment of all three periods, at the cost of three ground slopes
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Dominance
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

variable {D : ℝ} {m₀ K₀ : ℕ}

variable {ξ : ℂ} {ι : Type} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}

variable {L₀ : Fin m → Input → ℂ}

open InfiniteBox (quad quad_limit)
open Five.Exterior.Slab.AlongTime
variable {Z₁ : ℕ → Fin m → ℂ} {ψ : ℕ → ℕ}

variable {W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}

variable {n₀ s₀ : ι → ℕ} {Z₀ : ι → Fin m → ℂ}

variable {Q : ℕ → Fin 2 → Fin 2 → ℂ}

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace
variable {A₀ : ℕ → Fin m → Fin m → ℂ}

open Five.Exterior.Counts (Ready)
variable {ρ σ : ℝ}

variable {t₁ : ι → ℕ}

open Freeze
open Five.Exterior.Counts (RangeCost stretch distanceRate excessAt toll slope diag)
variable {M E : ℝ} {t₂ : ℕ}

open Five.Exterior.Counts (excess_line excess_rotate stretch_pos toll_nn toll_succ toll_zero)
variable {J₀ : ℕ}

def paid (β : ℝ) (l : ℕ) (f : Input → ℂ) (a b t : ℕ) :=
  exp (excessAt β l t a b) * (atBox β l f a b t).re

lemma paid_turn (h : Squared r f) (β : ℝ) (l a b t : ℕ) :
    paid β l f a b t = paid β l (rename cyc f) t a b := by
  rw [paid,paid,atBox_turn h.supported.cont,excess_rotate β l b t a]

lemma paid_read (β : ℝ) (l : ℕ) (f : Input → ℂ) (a b t : ℕ) :
    paid β l f a b t = exp ((t:ℝ)*slope β l a b) * reads β l f a b t := by
  rw [paid,reads,excess_line,exp_add,mul_assoc]

lemma paid_time (h : Squared r f) (p : 0 ≤ β) (l a b : ℕ) (e : 2*(r+1) < t) :
    paid β l f a b (t+1) ≤ exp (slope β l a b) * paid β l f a b t := by
  rw [paid_read,paid_read,← mul_assoc,← exp_add,Nat.cast_add,Nat.cast_one,add_mul,
    one_mul,add_comm (slope β l a b)]
  exact mul_le_mul_of_nonneg_left ((h.monotone p l a b e).2 _ (Nat.le_succ _)) (exp_pos _).le

def charge (β : ℝ) (l t : ℕ) :=
  slope β l (t+1) (t+1) + slope β l t (t+1) + slope β l t t

theorem paid_cube (h : Squared r f) (p : 0 ≤ β) (l : ℕ) (e : 2*(r+1) < t) :
    paid β l f (t+1) (t+1) (t+1) ≤ exp (charge β l t) * paid β l f t t t := by
  have w := h.turn cyc
  have a := paid_time h p l (t+1) (t+1) e
  have b := paid_time w p l t (t+1) e
  have c := paid_time (w.turn cyc) p l t t e
  rw [← paid_turn h,← paid_turn h] at b
  rw [← paid_turn w,← paid_turn w,← paid_turn h,← paid_turn h] at c
  rw [charge,exp_add,exp_add,mul_assoc,mul_assoc]
  refine a.trans (mul_le_mul_of_nonneg_left (b.trans ?_) (exp_pos _).le)
  exact mul_le_mul_of_nonneg_left c (exp_pos _).le

#print axioms paid_turn
#print axioms paid_read
#print axioms paid_time
#print axioms paid_cube

end YMCS.Marked.Corner.Dominance
