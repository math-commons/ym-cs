import CloverShellJoint
import CloverShellLoss
/-! One normalization cost for the entire product, after all unobserved links have been averaged. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}

lemma bundle_cont (b : ∀ i, Continuous (F i)) : Continuous (bundle F) :=
  continuous_finsetProd _ fun i _ => b i

theorem projects_product (c : Islands B F) (β : ℝ) :
    Projects (⋃ i, B i) β (bundle F) (blurred B F β) := by
  refine ⟨bundle_cont c.cont,bundle_cont (fun i => relax_cont _ _ (c.cont i)),
    blurred_fixed c β,?_⟩
  intro d b t
  let y (m : ℕ) := expectation β 0 (fun U => bundle (stage B F β m) U * d U)
  have h (m : ℕ) (q : m ≤ n) : y 0 = y m := by
    induction m with
    | zero => rfl
    | succ m ih => exact (ih (by omega)).trans (test_stage c β b t ⟨m,q⟩)
  have a : stage B F β 0 = F := by funext i; simp [stage]
  have g : stage B F β n = fun i => relax (B i) β (F i) := by
    funext i
    exact if_pos i.isLt
  have j := h n le_rfl
  unfold y at j
  rw [a,g] at j
  exact j

theorem common_cost (q : 0 ≤ β) (k : ℤ) (c : Islands B F)
    (v : Detached T (bundle F)) (w : Detached T (blurred B F β)) :
    ‖prodMean β k F - prodMean β k (fun i => relax (B i) β (F i))‖^2 ≤
      lossCost (⋃ i, B i) T β k (bundle F) (blurred B F β) :=
  loss_bound q k (projects_product c β) v w

end YMCS.Marked.Shell
end
