import FilterPowers

/-!
# Cutting the last few transfer factors from a polynomial
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.FrozenRank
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


open Freeze
open Quantize (Fits Pairs Table)
open CrossTrace (Grid)
open Stress (bareList)
open Five.Exterior.Slab.AlongTime
variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}
variable {L₀ : Fin m → Input → ℂ} {i₀ : Fin m}

variable {T : WilsonSlice.Mat I} {W : Fin m → WilsonSlice.Mat I}

open InfiniteBox.Frozen (frontAt moreAt)
variable {Δ Γ : Type} [Fintype Δ] [Fintype Γ] {ρ : ℝ}

variable {P₀ : Mask Δ} {Q₀ : Mask Γ}
variable {k₁ : ℕ}

variable [DecidableEq I]

def Mask.layer (P : Mask Δ) (T : WilsonSlice.Mat I) (a b : ℕ) :=
  ∑ i, (P.w i:ℂ) • T^(P.t i*a-b)

lemma Mask.self (P : Mask Δ) (h : T.IsHermitian) (a b : ℕ) :
    (P.layer T a b)ᴴ = P.layer T a b := by
  simp only [layer,conjTranspose_sum,conjTranspose_smul,conjTranspose_pow,h.eq,
    Complex.star_def,Complex.conj_ofReal]

lemma Mask.complete (P : Mask Δ) (T : WilsonSlice.Mat I) (k : ∀ i, b ≤ P.t i*a) :
    P.layer T a b * T^b = P.layer T a 0 := by
  simp only [layer,Matrix.sum_mul,Matrix.smul_mul,← pow_add,Nat.sub_zero]
  exact sum_congr rfl fun i _ => by rw [Nat.sub_add_cancel (k i)]

lemma Mask.prepare (P : Mask Δ) (T : WilsonSlice.Mat I) (k : ∀ i, b ≤ P.t i*a) :
    T^b * P.layer T a b = P.layer T a 0 := by
  simp only [layer,Matrix.mul_sum,Matrix.mul_smul,← pow_add,Nat.sub_zero]
  exact sum_congr rfl fun i _ => by rw [Nat.add_sub_of_le (k i)]

lemma Mask.product (P : Mask Δ) (T : WilsonSlice.Mat I) (k : ∀ i, b ≤ P.t i*a) :
    P.layer T a b * P.layer T a b = P.sq.layer T a (2*b) := by
  unfold layer
  rw [Matrix.sum_mul]
  simp only [sq,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← pow_add,Complex.ofReal_mul,add_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show P.t i*a-b+(P.t j*a-b) = P.t i*a+P.t j*a-2*b by
    have := k i
    have := k j
    omega,mul_comm (P.w j:ℂ)]

#print axioms Mask.self
#print axioms Mask.complete
#print axioms Mask.prepare
#print axioms Mask.product

end YMCS.Marked.Corner.FrozenRank
