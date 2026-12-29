import DominanceOrders

/-!
# Order bulk normalized positive insertions across nested rectangular boxes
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

open Five.Exterior.Counts (discarded split_heat retained_range size_hi)

open Clover (mirrorSite pointwise)

variable {j₀ s₀ s₁ t₀' : ℕ}

lemma paid_nn (h : Squared r f) (p : 0 ≤ β) (l a b : ℕ) (e : 2*(r+1) < t) :
    0 ≤ paid β l f a b t := by
  rw [paid_read]
  exact mul_nonneg (exp_pos _).le (h.monotone p l a b e).1

lemma stretch_time (h : Squared r f) (p : 0 ≤ β) (l a b : ℕ)
    (e : 2*(r+1) < t) (v : t ≤ s) :
    paid β l f a b s ≤ exp (((s:ℝ)-t)*slope β l a b) * paid β l f a b t := by
  rw [paid_read,paid_read,← mul_assoc,← exp_add,← add_mul,sub_add_cancel]
  exact mul_le_mul_of_nonneg_left ((h.monotone p l a b e).2 _ v) (exp_pos _).le

lemma stretch_price (g : RangeCost β l k₀ n J₀) (u : exp (stretch k₀ M*n)*n ≤ (J₀:ℝ))
    (w : a ∈ Set.Icc n J₀) (v : b ∈ Set.Icc n J₀) (i : t ≤ s) (j : s ≤ s₀) :
    ((s:ℝ)-t)*slope β l a b ≤ s₀ / (n:ℝ) * toll k₀ M n := by
  have d : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := g.floor;omega)
  have z := mul_le_mul_of_nonneg_left (g.slope_le w v) (sub_nonneg.mpr (Nat.cast_le.mpr i))
  rcases le_total (((s:ℝ)-t)*slope β l a b) 0 with y|y
  · exact y.trans (mul_nonneg (by positivity) (toll_nn ..))
  have x := mul_le_mul_of_nonneg_right u y
  have q : (s:ℝ)-t ≤ s₀ := (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr j)
  have b₁ := mul_le_mul_of_nonneg_right q (show 0 ≤ 5*log (k₀+1:ℝ) from
    mul_nonneg (by norm_num) (log_nonneg (by simp)))
  rw [toll,exp_neg,← div_eq_mul_inv,div_mul_div_comm,
    le_div_iff₀ (mul_pos d (exp_pos _))]
  linarith only [x,z,b₁,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s₀)
    (log_nonneg (by simp : 1 ≤ (k₀+1:ℝ)))]

def stretchCost (k : ℕ) (M : ℝ) (n s : ℕ) := exp (s/(n:ℝ) * toll k M n)

lemma along_edge (g : RangeCost β l k₀ n J₀) (u : exp (stretch k₀ M*n)*n ≤ (J₀:ℝ))
    (h : Squared r f) (e : 2*(r+1) < n) (w : a ∈ Set.Icc n J₀)
    (v : b ∈ Set.Icc n J₀) (y : n ≤ t) (i : t ≤ s) (j : s ≤ s₀) :
    paid β l f a b s ≤ stretchCost k₀ M n s₀ * paid β l f a b t :=
  (stretch_time h g.nn l a b (e.trans_le y) i).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (stretch_price g u w v i j))
      (paid_nn h g.nn _ _ _ (e.trans_le y)))

#print axioms paid_nn
#print axioms stretch_time
#print axioms stretch_price
#print axioms along_edge

end YMCS.Marked.Corner.Dominance
