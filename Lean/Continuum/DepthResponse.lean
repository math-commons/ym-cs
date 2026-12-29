import DepthStage
import DepthScale
import EnvelopeResponse

/-! Convergence of the raw linear response, on each fixed shape and for
arbitrary choices of positive couplings and Wilson branches. -/
set_option autoImplicit false
open Matrix Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Prediction Germ Stationary Schur.Depth
open ScoreRows.Propagation.Assembly
noncomputable section

variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}

def linearTree (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M)) (v : Space M) :
    Space (fine l M) :=
  fun e k => (liftAt l 1 τ C (normalized (1/l.val) (Vacuum.components (vel v) k)) e.1 e.2).re

theorem raw_component (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A)
    (ht : 0 < τ) (v : Space M) (k : Axis) :
    Vacuum.components (vel (fill (response B v))) k =
      liftAt l 1 τ C (normalized (1/l.val) (Vacuum.components (vel v) k)) := by
  obtain ⟨b,p,_⟩ := Schur.history (tower_properties (data old).2.1).1
  have i := filled_jet (g := fun t : ℝ => t • response B v)
    (zero_smul ℝ _) (ray_linear (response B v))
  have h := tree_tangent i (Eventually.of_forall fun _ => raw_tree_point _) k
  exact unit_solution b ht p h (Smoothing.MatrixData.Axial.actual B old k ht v)

theorem response_at (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A)
    (ht : 0 < τ) (v : Space M) :
    fill (response B v) = linearTree l τ C v := by
  funext e k
  rw [linearTree,← raw_component B old ht,Vacuum.components,vel,color_algebra,Complex.ofReal_re]

theorem tree_limit_raw (hl : 2 ≤ l.val) (ht : 0 < τ) (v : Space M) :
    Tendsto (fun n => linearTree l τ (iter l τ n (fine l M)) v) atTop
      (𝓝 (linearTree l τ (Schur.Depth.limit l τ (fine l M)) v)) := by
  refine tendsto_pi_nhds.mpr fun e => tendsto_pi_nhds.mpr fun k => ?_
  have z := lift_limit hl ht 1 (normalized (1/l.val) (Vacuum.components (vel v) k))
  exact (Complex.continuous_re.tendsto _).comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp z e.1) e.2)

def limitResponse (l : ℕ+) (τ : ℝ) (v : Space M) : Space2 l M :=
  restrictFree l M (linearTree l τ (Schur.Depth.limit l τ (fine l M)) v)

theorem response_limit (hl : 2 ≤ l.val) (ht : 0 < τ)
    {α : ℕ → ℝ} {F : ℕ → Field (fine l M) → ℝ} {Q : ℕ → Schur.Cov (fine l M)}
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (old : ∀ n, Inputs.Stage l τ (d n) (fine l M) (α n) (Q n) (F n))
    (B : ∀ n, Branch l M (α n) τ (F n)) (v : Space M) :
    Tendsto (fun n => response (B n) v) atTop (𝓝 (limitResponse l τ v)) := by
  have z := (tree_limit_raw hl ht v).comp hd
  apply ((regular_restrict (l := l) (M := M) _).continuousAt.tendsto.comp z).congr
  intro i
  simp only [Function.comp_apply,← (old i).covariance,← response_at (B i) (Inputs.solved (old i)) ht,
    retract]

end
end YMCS.Torus.Vacuum.Slice
