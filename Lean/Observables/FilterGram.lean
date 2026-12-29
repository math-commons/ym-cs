import FilterTrace

/-!
# One polynomial generates all three compatible Gram tables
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

lemma Mask.double (P : Mask Δ) (Q : Mask Γ) (h : T.IsHermitian)
    (v : ∀ i, b ≤ P.t i*a) (w : ∀ i, b ≤ Q.t i*a) (X Y : WilsonSlice.Mat I) :
    LengthChange.gram (P.layer T a b * X * Q.layer T a b) (P.layer T a b * Y * Q.layer T a b) =
      P.sq.test (fun j => Q.sq.test (fun k => markedTrace T X Y (j*a-2*b) (k*a-2*b))) := by
  let A := P.layer T a b
  let B := Q.layer T a b
  rw [LengthChange.gram,conjTranspose_mul,conjTranspose_mul,P.self h,Q.self h,
    ← Matrix.mul_assoc B,Matrix.mul_assoc _ A,← Matrix.mul_assoc A (A * X),
    ← Matrix.mul_assoc A A,P.product _ v,trace_mul_comm,← P.sq.sandwich Q.sq T X Y a (2*b),
    ← Q.product T w]
  simp only [Matrix.mul_assoc,B]

theorem Mask.rule (P : Mask Δ) (h : T.IsHermitian) (v : ∀ i, b ≤ P.t i*a)
    (u : W i₀ = T^b) :
    Fits i₀ (fun i j => P.sq.sq.test (fun s => markedTrace T (W i) (W j) (s*a-2*b) 0))
      (fun i j => P.sq.test (fun s => markedTrace T (W j) (W i) (s*a-2*b) 0))
      (fun i j => P.sq.sq.test (fun s => P.sq.test (fun t =>
        markedTrace T (W i.1 * (W i.2)ᴴ) (W j.1 * (W j.2)ᴴ) (s*a-2*b) (t*a-2*b)))) := by
  have w (i : Δ × Δ) : b ≤ P.sq.t i*a :=
    (v i.1).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  let A := fun i => P.sq.layer T a b * W i
  let B := fun i => (W i)ᴴ * P.layer T a b
  have z : B i₀ = P.layer T a 0 := by unfold B;rw [u,conjTranspose_pow,h.eq,P.prepare _ v]
  have x : A i₀ = B i₀ * B i₀ := by
    unfold A
    rw [z,u,P.sq.complete T w,P.product T (a:=a) (b:=0) (fun _ => Nat.zero_le _)]
  have y := Quantize.fits (o:=i₀) A B (by rw [z,P.self h]) x
  have t (i j) : A i * B j = P.sq.layer T a b * (W i * (W j)ᴴ) * P.layer T a b := by
    simp only [A,B,Matrix.mul_assoc]
  simp only [Quantize.tables,t] at y
  simp only [A,B,P.sq.left h w,P.right h v,P.sq.double P h w v] at y
  exact y

#print axioms Mask.double
#print axioms Mask.rule

end YMCS.Marked.Corner.FrozenRank
