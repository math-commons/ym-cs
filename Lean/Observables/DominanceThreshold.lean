import DominancePrice

/-!
# A fixed physical threshold suffices, independent of the mesh spacing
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

def Enough (k : ℕ) (z : ℝ) := 8 < distanceRate k 1*z ∧ 2 < stretch k 1*z

lemma enough_late (p : 0 < k₀) (v : 0 < σ) :
    ∀ᶠ L : ℝ in atTop, Enough k₀ (σ*L) := by
  have b : Tendsto (fun L : ℝ => σ*L) atTop atTop := tendsto_id.const_mul_atTop v
  exact ((b.const_mul_atTop (Five.Exterior.Counts.distance_pos p zero_lt_one)).eventually
    (eventually_gt_atTop 8)).and
    ((b.const_mul_atTop (stretch_pos p zero_lt_one)).eventually (eventually_gt_atTop 2))

lemma Enough.late {A : ι → ℝ} (h : Enough k₀ E) (b : Tendsto A φ (𝓝 E)) :
    ∀ᶠ i in φ, Enough k₀ (A i) :=
  ((b.const_mul (distanceRate k₀ 1)).eventually (lt_mem_nhds h.1)).and
    ((b.const_mul (stretch k₀ 1)).eventually (lt_mem_nhds h.2))

lemma enough_drop {x y : ℝ} (a : 2 ≤ x) (b : 2 ≤ y*x) :
    1 ≤ x*(1-exp (-y)) := by
  have k : 0 ≤ y := (pos_of_mul_pos_left (show 0 < y*x by linarith) (by linarith)).le
  have z : 1 ≤ (x-1)*y := by nlinarith only [b,mul_nonneg (sub_nonneg.mpr a) k]
  have c : (x-1)*(y+1) ≤ (x-1)*exp y :=
    mul_le_mul_of_nonneg_left (add_one_le_exp y) (by linarith only [a])
  rw [exp_neg,mul_sub,mul_one,← div_eq_mul_inv,le_sub_comm,div_le_iff₀ (exp_pos _)]
  linarith only [z,c]

lemma Enough.large (h : Enough k₀ (M*n)) (a : 2 ≤ n) : Large k₀ M n := by
  have x := h.1.le
  have y := h.2.le
  rw [← mul_assoc,← distance_eq] at x
  rw [← mul_assoc,← stretch_eq] at y
  refine ⟨x,?_,enough_drop (by exact_mod_cast a) y⟩
  exact le_trans (by linarith only [y] : (2:ℝ) ≤ stretch k₀ M*n+1) (add_one_le_exp _)

#print axioms enough_late
#print axioms Enough.late
#print axioms enough_drop
#print axioms Enough.large

end YMCS.Marked.Corner.Dominance
