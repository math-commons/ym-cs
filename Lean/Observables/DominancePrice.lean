import DominanceMass

/-!
# Costs depend only on the product of the rate and the initial length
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

def surcharge (k : ℕ) (z : ℝ) := 15*log (k+1:ℝ)*exp (-(stretch k 1*z))

def price (k : ℕ) (z : ℝ) :=
  exp (2*surcharge k z) * (k + (k.factorial:ℝ)*exp (-z))

lemma distance_eq (k : ℕ) (M : ℝ) : distanceRate k M = distanceRate k 1*M := by
  unfold Five.Exterior.Counts.distanceRate
  ring

lemma stretch_eq (k : ℕ) (M : ℝ) : stretch k M = stretch k 1*M := by
  unfold Five.Exterior.Counts.stretch
  rw [distance_eq k M]
  ring

lemma surcharge_eq (k n : ℕ) (M : ℝ) : toll k M n = surcharge k (M*n) := by
  rw [toll,stretch_eq,mul_assoc (stretch k 1),surcharge]

lemma price_cont (k : ℕ) : Continuous (price k) := by
  unfold price surcharge
  fun_prop

lemma tends (p : 0 < k₀) : Tendsto (price k₀) atTop (𝓝 (k₀:ℝ)) := by
  have t : Tendsto (surcharge k₀) atTop (𝓝 0) := by
    have u := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (stretch_pos p zero_lt_one))).const_mul
        (15*log (k₀+1:ℝ))
    rw [mul_zero] at u
    exact u
  have v := (Real.continuous_exp.tendsto _).comp (t.const_mul 2)
  have w := v.mul ((tendsto_exp_neg_atTop_nhds_zero.const_mul (k₀.factorial:ℝ)).const_add
    (k₀:ℝ))
  rw [mul_zero,exp_zero,one_mul,mul_zero,add_zero] at w
  exact w

theorem estimate (a : Ready β l k₀ n M) (h : Large k₀ M n) (b : Squared r f)
    (e : 2*(r+1) < n) (g : Thermodynamic β l m₀ μ) :
    (m₀:ℝ)*(law β l f).re ≤ price k₀ (M*n) * ‖cubeRead β l f n‖ := by
  refine (infinite a h b e g).trans ?_
  rw [correctedRead,paid,← mul_assoc,price,← surcharge_eq]
  exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity :
    0 ≤ exp (toll k₀ M n) * exp (excessAt β l n n n))).trans
    (mul_le_mul_of_nonneg_right (price_bound a h) (norm_nonneg _))

#print axioms distance_eq
#print axioms stretch_eq
#print axioms surcharge_eq
#print axioms price_cont
#print axioms tends
#print axioms estimate

end YMCS.Marked.Corner.Dominance
