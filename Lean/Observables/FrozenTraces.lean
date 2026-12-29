import FrozenProduct

/-!
# Three simultaneous trace identities around an internal cut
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

def markedTrace [DecidableEq I] (T X Y : WilsonSlice.Mat I) (a b : ℕ) :=
  trace (T^a * X * T^b * Yᴴ)

lemma left_gram [DecidableEq I] (h : T.IsHermitian) (a : ℕ) (X Y : WilsonSlice.Mat I) :
    LengthChange.gram (T^a * X) (T^a * Y) = markedTrace T X Y (2*a) 0 := by
  rw [LengthChange.gram,conjTranspose_mul,conjTranspose_pow,h.eq,Matrix.mul_assoc,
    ← Matrix.mul_assoc (T^a),← pow_add,trace_mul_comm,markedTrace,two_mul,pow_zero,Matrix.mul_one]

lemma right_gram [DecidableEq I] (h : T.IsHermitian) (b : ℕ) (X Y : WilsonSlice.Mat I) :
    LengthChange.gram (Xᴴ * T^b) (Yᴴ * T^b) = markedTrace T Y X (2*b) 0 := by
  rw [LengthChange.gram,conjTranspose_mul,conjTranspose_pow,h.eq,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,← pow_add,
    markedTrace,two_mul,pow_zero,Matrix.mul_one]

lemma double_gram [DecidableEq I] (h : T.IsHermitian) (a b : ℕ) (X Y : WilsonSlice.Mat I) :
    LengthChange.gram (T^a * X * T^b) (T^a * Y * T^b) = markedTrace T X Y (2*a) (2*b) := by
  rw [LengthChange.gram,conjTranspose_mul,conjTranspose_mul,conjTranspose_pow,conjTranspose_pow,h.eq,
    ← Matrix.mul_assoc (T^b),Matrix.mul_assoc _ (T^a),← Matrix.mul_assoc (T^a) (T^a * X),
    ← Matrix.mul_assoc (T^a) (T^a),← pow_add,trace_mul_comm,markedTrace,two_mul,two_mul,pow_add T b b]
  simp only [Matrix.mul_assoc]

lemma rule [DecidableEq I] (h : T.IsHermitian) (e : a = r+1+2*b)
    (u : W i₀ = T^(r+1)) :
    Fits i₀ (fun i j => markedTrace T (W i) (W j) (2*a) 0)
      (fun i j => markedTrace T (W j) (W i) (2*b) 0)
      (fun i j => markedTrace T (W i.1 * (W i.2)ᴴ) (W j.1 * (W j.2)ᴴ) (2*a) (2*b)) := by
  let A := fun i => T^a * W i
  let B := fun i => (W i)ᴴ * T^b
  have z : B i₀ = T^(r+1+b) := by unfold B;rw [u,conjTranspose_pow,h.eq,← pow_add]
  have x : A i₀ = B i₀ * B i₀ := by
    unfold A
    rw [z,u,← pow_add,← pow_add,show a+(r+1)=r+1+b+(r+1+b) by omega]
  have y := Quantize.fits (o:=i₀) A B (by rw [z,conjTranspose_pow,h.eq]) x
  have t (i j) : A i * B j = T^a * (W i * (W j)ᴴ) * T^b := by
    simp only [A,B,Matrix.mul_assoc]
  simp only [Quantize.tables,t] at y
  simp only [A,B,left_gram h,right_gram h,double_gram h] at y
  exact y

#print axioms left_gram
#print axioms right_gram
#print axioms double_gram
#print axioms rule

end YMCS.Marked.Corner.FrozenRank
