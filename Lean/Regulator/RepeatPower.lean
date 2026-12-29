import RepeatRelated
import RepeatNormal
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

variable {v v' : State M → ℂ} {w w' : State N → ℂ}


lemma Related.direct (a : Same x y U V) (h : Related x y (n+1) v w) :
    Related x y n (dirac U *ᵥ v) (dirac V *ᵥ w) := by
  simp only [stencil,sub_mulVec,add_mulVec,one_mulVec,sum_mulVec]
  have t := h.mono (Nat.le_succ n)
  exact (t.add t).sub (relate_sum fun i => (h.along a i (plus i)).add (h.against a i (minus i)))

lemma Related.adj (a : Same x y U V) (h : Related x y (n+1) v w) :
    Related x y n ((dirac U)ᴴ *ᵥ v) ((dirac V)ᴴ *ᵥ w) := by
  simp only [stencil,conjTranspose_sub,conjTranspose_add,conjTranspose_sum,
    conjTranspose_one,conjTranspose_conjTranspose,sub_mulVec,add_mulVec,one_mulVec,sum_mulVec]
  have t := h.mono (Nat.le_succ n)
  exact (t.add t).sub (relate_sum fun i => (h.against a i (plus i)).add (h.along a i (minus i)))

lemma Related.normal (a : Same x y U V) (h : Related x y (n+2) v w) :
    Related x y n (residual U *ᵥ v) (residual V *ᵥ w) := by
  simp only [residual,scale,sub_mulVec,one_mulVec,← mulVec_mulVec,conjTranspose_smul,
    star_trivial,smul_mulVec]
  exact (h.mono (by omega : n ≤ n+2)).sub
    ((((h.direct a).smul (1/5)).adj a).smul (1/5))

theorem Related.powers (a : Same x y U V) (h : Related x y (2*n) v w) :
    Related x y 0 (residual U^n *ᵥ v) (residual V^n *ᵥ w) := by
  induction n generalizing v w with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.mul_succ] at h
    rw [pow_succ,pow_succ,← mulVec_mulVec,← mulVec_mulVec]
    exact ih (h.normal a)

theorem diagonal (a : Same x y U V) (b : Tall (2*n+1) M) (c : Tall (2*n+1) N)
    (i : Internal) :
    (residual U^n) (x,i) (x,i) = (residual V^n) (y,i) (y,i) := by
  have z := (delta x y b c i).powers a (0:Offset) (by intro j; simp) i
  simpa [turn_zero,at_zero,Matrix.mulVec_single] using z

end Repeated

end
end YMCS.Torus.Vacuum.Forest
