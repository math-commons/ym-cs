import DominanceNested

/-!
# Enclose a finite rectangle between the thermodynamic state and the initial cube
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

lemma corrected_down (a : Ready β l k₀ j₀ M) (u : Large k₀ M j₀)
    (h : Squared r f) (e : 2*(r+1) < j₀) (i : j₀ ≤ n) (p : n ≤ t) :
    correctedRead β l k₀ M f t ≤ correctedRead β l k₀ M f n := by
  induction t,p using Nat.le_induction with
  | base => exact le_rfl
  | succ t v ih => exact (corrected_step a u h e (i.trans v)).trans ih

lemma upper_cube (a : Ready β l k₀ j₀ M) (u : Large k₀ M j₀)
    (h : Squared r f) (e : 2*(r+1) < j₀) (i : j₀ ≤ n) :
    paid β l f n n n ≤ price k₀ (M*j₀) * ‖cubeRead β l f j₀‖ := by
  have nn := paid_nn h a.nn l n n (e.trans_le i)
  have o : paid β l f n n n ≤ correctedRead β l k₀ M f n :=
    le_mul_of_one_le_left nn (one_le_exp_iff.mpr (toll_nn ..))
  refine (o.trans (corrected_down a u h e le_rfl i)).trans ?_
  rw [correctedRead,paid,← mul_assoc,Dominance.price,← surcharge_eq]
  exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity :
    0 ≤ exp (toll k₀ M j₀) * exp (excessAt β l j₀ j₀ j₀))).trans
    (mul_le_mul_of_nonneg_right (price_bound a u) (norm_nonneg _))

theorem Frame.bounds (b : Frame β l k₀ n s₀ M) (a : Ready β l k₀ j₀ M)
    (u : Large k₀ M j₀) (h : Squared r f) (e : 2*(r+1) < j₀) (i : j₀ ≤ n)
    (g : Thermodynamic β l m₀ μ)
    (X : x ∈ Set.Icc n s₀) (Y : y ∈ Set.Icc n s₀) (Z : z ∈ Set.Icc n s₀) :
    (m₀:ℝ)*(law β l f).re ≤ exp (toll k₀ M s₀) *
        (stretchCost k₀ M n s₀ ^ 3 * paid β l f x y z) ∧
    paid β l f x y z ≤ stretchCost k₀ M n s₀ ^ 3 *
      (price k₀ (M*j₀) * ‖cubeRead β l f j₀‖) := by
  have q := e.trans_le i
  have lower : (m₀:ℝ)*(law β l f).re ≤ correctedRead β l k₀ M f s₀ :=
    le_of_tendsto (limit a.rank a.rate h g) ((eventually_ge_atTop s₀).mono
      fun _ w => corrected_down a u h e (i.trans b.low) w)
  constructor
  · exact lower.trans (mul_le_mul_of_nonneg_left
      (b.nested h q X.1 Y.1 Z.1 X.2 Y.2 Z.2 le_rfl le_rfl le_rfl) (exp_pos _).le)
  exact (b.nested h q le_rfl le_rfl le_rfl X.1 Y.1 Z.1 X.2 Y.2 Z.2).trans
    (mul_le_mul_of_nonneg_left (upper_cube a u h e i) (pow_nonneg (exp_pos _).le _))

#print axioms corrected_down
#print axioms upper_cube
#print axioms Frame.bounds

end YMCS.Marked.Corner.Dominance
