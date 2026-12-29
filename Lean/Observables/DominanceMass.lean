import DominanceCubes

/-!
# Recover the leading rank in the comparison cost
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

lemma mass (a : Ready β l k₀ n M) :
    exp (Lattice.error β l n n n) ≤ k₀ + (k₀.factorial:ℝ)*exp (-(M*n)) := by
  have b : n ∈ Set.Icc n (2*Five.Exterior.Counts.size k₀*(2^0*n)) := by
    have u := size_hi k₀
    exact ⟨le_rfl,by rw [pow_zero,one_mul];exact Nat.le_mul_of_pos_left _ (by omega)⟩
  have e := a.tail (i:=0) b b
  rw [pow_zero,one_mul,← exp_nat_mul,mul_neg,mul_comm (n:ℝ)] at e
  rw [← split_heat a.nn a.floor]
  refine add_le_add (retained_range a.nn a.floor ..).2 ?_
  have t : (1:ℝ) ≤ k₀.factorial := by exact_mod_cast Nat.factorial_pos k₀
  by_contra! u
  have y := pow_lt_pow_left₀ u (by positivity) a.rank.ne'
  rw [mul_pow] at y
  exact y.not_ge (e.trans (mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_right₀ t a.rank) (by positivity)))

lemma slope_cube (a : Ready β l k₀ n M) (h : Large k₀ M n) :
    (n:ℝ)*slope β l n n ≤ toll k₀ M n := by
  obtain ⟨j,g,u,w⟩ := reach a h le_rfl
  have t : n ∈ Set.Icc n j := ⟨le_rfl,by omega⟩
  rcases le_total (slope β l n n) 0 with b|b
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) b).trans (toll_nn ..)
  have e := (mul_le_mul_of_nonneg_right u b).trans (g.slope_le t t)
  rw [toll,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [e,log_nonneg (by simp : 1 ≤ (k₀+1:ℝ))]

lemma price_bound (a : Ready β l k₀ n M) (h : Large k₀ M n) :
    exp (toll k₀ M n) * exp (excessAt β l n n n) ≤
      exp (2*toll k₀ M n) * (k₀ + (k₀.factorial:ℝ)*exp (-(M*n))) := by
  rw [excess_line,exp_add,← mul_assoc,← exp_add]
  exact mul_le_mul (exp_le_exp.mpr (by linarith only [slope_cube a h])) (mass a)
    (exp_pos _).le (exp_pos _).le

#print axioms mass
#print axioms slope_cube
#print axioms price_bound

end YMCS.Marked.Corner.Dominance
