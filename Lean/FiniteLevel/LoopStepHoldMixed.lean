import LoopStepHoldDiff
/-!
# Mixed trace products with contractions and the relative derivative price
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

variable {A B : Mat I} {K L a : ℝ} {j : ℕ}
theorem holder (s : ∀ X, P X → Xᴴ = X)
    (u : 1 ≤ n) (f : 0 ≤ L) (b : ∀ A, P A → ‖A‖ ≤ L)
    (k : ∀ A, P A → ‖trace (A^(n+n))‖ ≤ K)
    (x : Run P (n+n) j X) : ‖trace X‖ ≤ K :=
  x.contract (fun Y p => by rwa [s _ p]) f b (fun _ y => pure s u f b k y)

theorem relative (s : Aᴴ = A) (t : Bᴴ = B) (u : 1 ≤ n) (c : 0 ≤ a)
    (p : ‖trace (A^(n+n))‖ ≤ K) (q : ‖trace (B^(n+n))‖ ≤ K) :
    ‖trace ((A+a • B)^(n+n))-trace (A^(n+n))‖ ≤ ((1+a)^(n+n)-1)*K := by
  let P (X : Mat I) := X=A ∨ X=B
  have b (X : Mat I) (x : P X) : ‖X‖ ≤ max ‖A‖ ‖B‖ := by
    rcases x with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h (X : Mat I) (x : P X) : Xᴴ = X := by
    rcases x with rfl|rfl <;> assumption
  have k (X : Mat I) (x : P X) : ‖trace (X^(n+n))‖ ≤ K := by
    rcases x with rfl|rfl <;> assumption
  have v := expand (P:=P) (A:=A) (B:=B) (Or.inl rfl) (Or.inr rfl) c
    (fun _ y => pure h u ((norm_nonneg _).trans (le_max_left _ _)) b k y)
    Run.empty (m:=n+n) rfl
  simpa only [Matrix.mul_one] using v

end Wind
end Step

#print axioms Step.Wind.holder
#print axioms Step.Wind.relative

end YMCS.Torus.WilsonLoop.Time
