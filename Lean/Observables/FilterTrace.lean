import FilterLayer

/-!
# Expand the signed traces from one or two filters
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

lemma Mask.trace (P : Mask Δ) (T X Y : WilsonSlice.Mat I) (a b : ℕ) :
    Matrix.trace (P.layer T a b * X * Yᴴ) =
      P.test (fun j => markedTrace T X Y (j*a-b) 0) := by
  simp only [layer,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,
    test,markedTrace,pow_zero,Matrix.mul_one]

lemma Mask.sandwich (P : Mask Δ) (Q : Mask Γ) (T X Y : WilsonSlice.Mat I) (a b : ℕ) :
    Matrix.trace (P.layer T a b * X * Q.layer T a b * Yᴴ) =
      P.test (fun j => Q.test (fun k => markedTrace T X Y (j*a-b) (k*a-b))) := by
  unfold layer
  rw [Matrix.sum_mul,Matrix.sum_mul,Matrix.sum_mul,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.smul_mul,trace_smul,smul_eq_mul]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
    trace_sum,smul_eq_mul,test,markedTrace]

lemma Mask.left (P : Mask Δ) (h : T.IsHermitian) (k : ∀ i, b ≤ P.t i*a)
    (X Y : WilsonSlice.Mat I) :
    LengthChange.gram (P.layer T a b * X) (P.layer T a b * Y) =
      P.sq.test (fun j => markedTrace T X Y (j*a-2*b) 0) := by
  rw [LengthChange.gram,conjTranspose_mul,P.self h,Matrix.mul_assoc,
    ← Matrix.mul_assoc (P.layer T a b),P.product _ k,trace_mul_comm,P.sq.trace]

lemma Mask.right (P : Mask Δ) (h : T.IsHermitian) (k : ∀ i, b ≤ P.t i*a)
    (X Y : WilsonSlice.Mat I) :
    LengthChange.gram (Xᴴ * P.layer T a b) (Yᴴ * P.layer T a b) =
      P.sq.test (fun j => markedTrace T Y X (j*a-2*b) 0) := by
  rw [LengthChange.gram,conjTranspose_mul,P.self h,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
    P.product _ k,P.sq.trace]

#print axioms Mask.trace
#print axioms Mask.sandwich
#print axioms Mask.left
#print axioms Mask.right

end YMCS.Marked.Corner.FrozenRank
