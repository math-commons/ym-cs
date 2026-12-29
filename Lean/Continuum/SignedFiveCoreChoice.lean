import SignedFiveChosenLimit
import SignedFiveJointComplex
/-! An actual one-block choice on each compatible mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

open MarkFlow Torus.Vacuum.Forest
variable {M : Shape} {o : ℕ+} {τ θ : ℝ}
variable {X : Comparison.Test N}

variable {R P : Selection}

def coreGate (o : ℕ+) (M : Shape) (q : Mesh 1) {τ : ℝ} (p : 0 < τ) :=
  ((coreCut o M (cooling o q)).fail (show 0 ≤ cooling o q/τ from
    (div_pos (div_pos (beta_pos q) (by positivity)) p).le)).rest

lemma fail_recover (D : Cut o M) (p : 0 ≤ t) :
    ((D.fail p).rest.rest) = D.fail p := by
  have z (X : Comparison.Test (Cells.fine o M)) : X.rest.rest = X := by
    cases X
    simp only [Comparison.Test.rest]
    congr 1
    funext U
    ring
  exact z _

lemma JointComplex.reject (g : JointComplex k o τ q M n j) (p : 0 < τ)
    (x : Fin n → Site (Cells.fine o M)) (A : Fin n → Field (Cells.fine o M) → ℂ)
    (h : ∀ i, Box 7 (A i)) :
    ‖weigh (beta 1 q.a) k (coreGate o M q p).rest (scatter x A)‖ ≤ q.a^(j+1) := by
  let z := fun i => x i - pivot (Cells.fine o M)
  let H := fun i => shiftedTo (z i) (A i)
  have u (i) : shiftedTo (pivot _-x i) (H i) = A i := by
    funext U
    have e := shift_back (z i) (A i) U
    rw [show pivot _-z i-pivot _ = pivot _-x i by unfold z; abel] at e
    exact e
  rw [coreGate,fail_recover]
  have a : 7 ≤ spanFine o := by
    unfold spanFine reachFace reach
    have b := o.pos
    omega
  exact g _ H (fun i => pivot _-x i) (fun i => by rw [u]; exact (h i).grow a)

end YMCS.Marked.Shell.LocalPhase
end
