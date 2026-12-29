import LoopStepHoldCut
/-!
# A uniform deficit in all mixed even trace products
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Wind
open Interlace
open WilsonSlice (Mat)
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]
variable {P : Mat I → Prop} {X Y : Mat I} {n m : ℕ}

variable {M K : ℝ}
lemma gap (s : ∀ X, P X → Xᴴ = X) (p : P X)
    (b : ∀ A, Run P (n+n) 0 A → ‖trace A‖ ≤ M) (k : ‖trace (X^(n+n))‖ ≤ K)
    {d : ℕ} (v : m+d=n) (u : 1 ≤ m) (y : Run P (n+n-m) 0 Y) :
    ‖trace (X^m*Y)‖ + (M-K)/(2:ℝ)^(d+1) ≤ M := by
  induction d generalizing m Y with
  | zero =>
    simp only [Nat.add_zero] at v
    subst m
    rw [Nat.add_sub_cancel] at y
    have a : Run P n 0 Yᴴ := y.adj (fun X h => by rwa [s _ h])
    have h := schwarz (X^n) Y
    rw [conjTranspose_pow,s _ p,← pow_add] at h
    have w := (Complex.re_le_norm _).trans k
    have z := (Complex.re_le_norm _).trans (b _ (a.join y))
    norm_num
    linarith
  | succ d ih =>
    obtain ⟨B,C,r,t,e⟩ := split y (by omega)
    have a : Run P n 0 Cᴴ := t.adj (fun X h => by rwa [s _ h])
    obtain ⟨Z,j,q⟩ := twice s p r u (by omega)
    have h := schwarz (X^m*B) C
    rw [q] at h
    have z := (Complex.re_le_norm _).trans (b _ (a.join t))
    have w := ih (m:=m+1) (by omega) (by omega) j
    have f := Complex.re_le_norm (trace (X^(m+1)*Z))
    rw [e,← Matrix.mul_assoc,show (M-K)/(2:ℝ)^(d+1+1)=(M-K)/2^(d+1)/2 by rw [pow_succ _ (d+1)]; ring]
    linarith

end Wind
end Step

#print axioms Step.Wind.gap

end YMCS.Torus.WilsonLoop.Time
