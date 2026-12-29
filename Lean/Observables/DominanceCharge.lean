import DominanceStep

/-!
# Pay all three increments with the decrease of the exponential correction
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

lemma charge_raw (g : RangeCost β l k₀ t J₀) (v : t+1 ≤ J₀) :
    (J₀:ℝ) * charge β l t ≤ 15 * log (k₀+1:ℝ) := by
  have a : t ∈ Set.Icc t J₀ := ⟨le_rfl,by omega⟩
  have b : t+1 ∈ Set.Icc t J₀ := ⟨Nat.le_succ _,v⟩
  rw [charge,mul_add,mul_add]
  linarith only [g.slope_le b b,g.slope_le a b,g.slope_le a a]

lemma charge_small (g : RangeCost β l k₀ t J₀) (v : t+1 ≤ J₀)
    (u : exp (stretch k₀ M*t)*t ≤ (J₀:ℝ)) :
    (t:ℝ)*charge β l t ≤ toll k₀ M t := by
  rcases le_total (charge β l t) 0 with a|a
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) a).trans (toll_nn ..)
  have h := (mul_le_mul_of_nonneg_right u a).trans (charge_raw g v)
  rw [toll,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [h]

lemma charge_cover (g : RangeCost β l k₀ t J₀) (v : t+1 ≤ J₀)
    (u : exp (stretch k₀ M*t)*t ≤ (J₀:ℝ))
    (y : 1 ≤ (t:ℝ)*(1-exp (-stretch k₀ M))) :
    toll k₀ M (t+1) + charge β l t ≤ toll k₀ M t := by
  have w := charge_small g v u
  have h := mul_le_mul_of_nonneg_right y (toll_nn k₀ M t)
  rw [toll_succ]
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ) by have := g.floor;exact_mod_cast (by omega : 0 < t))
  linarith only [w,h]

def Large (k₀ : ℕ) (M : ℝ) (n : ℕ) :=
  8 ≤ distanceRate k₀ M*n ∧ 2 ≤ exp (stretch k₀ M*n) ∧ 1 ≤ (n:ℝ)*(1-exp (-stretch k₀ M))

lemma Large.mono (v : Large k₀ M n) (p : 0 < k₀) (q : 0 < M) (c : n ≤ t) :
    Large k₀ M t := by
  have a : (n:ℝ) ≤ t := by exact_mod_cast c
  have b := stretch_pos p q
  exact ⟨v.1.trans (mul_le_mul_of_nonneg_left a
    (Five.Exterior.Counts.distance_pos p q).le),
    v.2.1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left a b.le)),
    v.2.2.trans (mul_le_mul_of_nonneg_right a (sub_nonneg.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr b.le))))⟩

#print axioms charge_raw
#print axioms charge_small
#print axioms charge_cover
#print axioms Large.mono

end YMCS.Marked.Corner.Dominance
