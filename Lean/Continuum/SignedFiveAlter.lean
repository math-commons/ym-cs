import SignedFiveProducts
/-! Change one of the patches without placing any restriction on the other positions. -/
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

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

variable {D : Fin n → Field N → ℂ}

lemma scatter_int (β : ℝ) (k : ℤ) (x : Fin n → Site N) (h : ∀ j, Box 7 (A j)) :
    Integrable (fun U => density β k U * scatter x A U) (prior N) :=
  integ _ _ (scatter_meas (fun j => (h j).meas)) (scatter_small (fun j => (h j).small))

lemma scatter_sub (x : Fin n → Site N) (p : Fin n) (A D : Fin n → Field N → ℂ)
    (a : ∀ j, j ≠ p → D j = A j) (U : Field N) :
    scatter x A U - scatter x D U =
      scatter x (fun j => if j = p then A j - D j else A j) U := by
  let R := fun (V : Fin n → Field N → ℂ) j => V j (slide (x j-pivot N) U)
  have e (V : Fin n → Field N → ℂ) (b : ∀ j, j ≠ p → V j = A j) :
      scatter x V U = R V p * ∏ j ∈ univ.erase p, R A j := by
    change (∏ j, R V j) = _
    rw [← mul_prod_erase _ _ (mem_univ p)]
    congr 1
    exact prod_congr rfl fun j h => by unfold R; rw [b j (mem_erase.mp h).1]
  rw [e A (fun _ _ => rfl), e D a, e _ (fun _ h => if_neg h),← sub_mul]
  simp [R]

lemma scatter_diff (β : ℝ) (k : ℤ) (x : Fin n → Site N) (p : Fin n)
    (h : ∀ j, Box 7 (A j)) (l : ∀ j, Box 7 (D j)) (b : ∀ j, j ≠ p → D j = A j) :
    expectation β k (scatter x A) - expectation β k (scatter x D) =
      expectation β k (scatter x (fun j => if j = p then A j - D j else A j)) := by
  simp only [expectation,← sub_div,← integral_sub (scatter_int β k x h) (scatter_int β k x l),
    ← mul_sub,scatter_sub x p A D b]

end YMCS.Marked.Shell.LocalPhase
end
