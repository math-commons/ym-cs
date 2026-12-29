import CloverShellSlideSets
/-! An exterior test missing the translated projection region annihilates that entire sum of residuals. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}

lemma against_push (c : Projects S β f h) (q : Continuous D)
    (b : Detached (spreadSites A S) D) (t : v ∈ A) :
    expectation β 0 (fun U => D U * push v (fun W => f W-h W) U) = 0 := by
  have y : Detached S (push (-v) D) := by
    apply push_detached b
    intro z a
    exact ⟨v,t,z,a,by abel⟩
  have j : Continuous (fun U => D U * push v (fun W => f W-h W) U) :=
    q.mul (push_cont v (c.src.sub c.dst))
  rw [← push_avg β 0 (-v) j]
  unfold push
  simp only [push_back]
  exact against_residual c (push_cont (-v) q) y

theorem against_window (c : Projects S β f h) (q : Continuous D)
    (b : Detached (spreadSites A S) D) :
    expectation β 0 (fun U => D U * windowSum A (fun W => f W-h W) U) = 0 := by
  let Y (v : Site N) := fun U => D U * push v (fun W => f W-h W) U
  have y (v : Site N) (_ : v ∈ A) := weighted (f:=Y v) (q.mul (push_cont v (c.src.sub c.dst))) β 0
  have j : expectation β 0 (fun U => D U * windowSum A (fun W => f W-h W) U) =
      ∑ v ∈ A, expectation β 0 (Y v) := by
    simp only [windowSum,Y,mul_sum,expectation]
    rw [integral_finsetSum _ y,Finset.sum_div]
  exact j.trans (sum_eq_zero fun _ t => against_push c q b t)

end YMCS.Marked.Shell
end
