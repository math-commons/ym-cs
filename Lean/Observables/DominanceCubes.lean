import DominanceCharge

/-!
# Monotone corrected cube expectations and the thermodynamic endpoint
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

def correctedRead (β : ℝ) (l k : ℕ) (M : ℝ) (f : Input → ℂ) (t : ℕ) :=
  exp (toll k M t) * paid β l f t t t

lemma reach (a : Ready β l k₀ n M) (h : Large k₀ M n) (v : n ≤ t) :
    ∃ j, RangeCost β l k₀ t j ∧ exp (stretch k₀ M*t)*t ≤ (j:ℝ) ∧ t+1 ≤ j := by
  have b := h.mono a.rank a.rate v
  obtain ⟨j,g,k⟩ := a.all_times v b.1
  have u : (2:ℝ)*t ≤ j := (mul_le_mul_of_nonneg_right b.2.1 (Nat.cast_nonneg _)).trans k
  have w : 2*t ≤ j := by exact_mod_cast u
  exact ⟨j,g,k,by have := g.floor;omega⟩

lemma corrected_step (a : Ready β l k₀ n M) (h : Large k₀ M n) (b : Squared r f)
    (e : 2*(r+1) < n) (v : n ≤ t) :
    correctedRead β l k₀ M f (t+1) ≤ correctedRead β l k₀ M f t := by
  obtain ⟨j,g,u,w⟩ := reach a h v
  have z := charge_cover g w u (h.mono a.rank a.rate v).2.2
  have y : 0 ≤ paid β l f t t t := by
    rw [paid_read]
    exact mul_nonneg (exp_pos _).le (b.monotone a.nn l _ _ (e.trans_le v)).1
  refine (mul_le_mul_of_nonneg_left (paid_cube b a.nn l (e.trans_le v))
    (exp_pos (toll k₀ M (t+1))).le).trans ?_
  rw [← mul_assoc,← exp_add,correctedRead]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr z) y

lemma limit (p : 0 < k₀) (h : 0 < M) (b : Squared r f) (g : Thermodynamic β l m₀ μ) :
    Tendsto (correctedRead β l k₀ M f) atTop (𝓝 ((m₀:ℝ) * (law β l f).re)) := by
  have u := g.cubes.add (toll_zero p h)
  rw [add_zero] at u
  have a := (Real.continuous_exp.tendsto _).comp u
  rw [exp_log (by exact_mod_cast g.rank : 0 < (m₀:ℝ))] at a
  refine (a.mul ((Complex.continuous_re.tendsto _).comp
    (b.supported.converges g Corner.cubes))).congr fun t => ?_
  simp only [Function.comp_apply,id_eq,correctedRead,paid,Five.Exterior.Counts.diag,add_comm (excessAt ..),
    exp_add,mul_assoc]

theorem infinite (a : Ready β l k₀ n M) (h : Large k₀ M n) (b : Squared r f)
    (e : 2*(r+1) < n) (g : Thermodynamic β l m₀ μ) :
    (m₀:ℝ) * (law β l f).re ≤ correctedRead β l k₀ M f n := by
  refine le_of_tendsto (limit a.rank a.rate b g) ?_
  filter_upwards [eventually_ge_atTop n] with t u
  induction t, u using Nat.le_induction with
  | base => exact le_rfl
  | succ t v ih => exact (corrected_step a h b e v).trans ih

#print axioms reach
#print axioms corrected_step
#print axioms limit
#print axioms infinite

end YMCS.Marked.Corner.Dominance
