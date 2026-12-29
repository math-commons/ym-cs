import CloverShellCap
/-! Log-free tails on every sufficiently fine moving pure torus, and the exact signed variation price for the corresponding local event. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {δ : ℝ} {i : ℕ}

def FaceControl (N : Shape) (β : ℝ) (k : ℤ) (P : ℝ) :=
  ∀ e : Site N × Axis, ∀ s : ℝ,
    absolute β k (excess e s) / ‖Z N β k‖ ≤ Real.exp (P - β*s/128)

theorem variation_faces (k : ℤ) (h : L ∈ sizes) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ᶠ r : Mesh 1 in approach thermalNode L,
      FaceControl r.sides (beta 1 r.a) k
        (A + 11/2 * halfCost k δ r + Real.log (ratio r.sides (beta 1 r.a) k)) := by
  obtain ⟨δ,A,p,v,q⟩ := rectangular k h
  refine ⟨δ,A,p,v,?_⟩
  filter_upwards [q] with r t e s
  have u := per_face (beta_pos r).le k e (Real.exp_pos _).le (t e s).1 (t e s).2
  refine (div_le_div_of_nonneg_right u (norm_nonneg _)).trans_eq ?_
  rw [mul_div_assoc,← ratio]
  conv_rhs => rw [add_sub_right_comm,Real.exp_add,Real.exp_log (ratio_pos (beta_pos r).le _ _)]

theorem pure_faces (h : L ∈ sizes) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : Mesh 1 in approach thermalNode L,
      FaceControl r.sides (beta 1 r.a) 0 A := by
  obtain ⟨δ,A,_,v,q⟩ := variation_faces 0 h
  refine ⟨A,v,?_⟩
  filter_upwards [q] with r t
  simpa only [halfCost,ratio_zero _ (beta_pos r).le,Real.log_one,mul_zero,add_zero] using t

end YMCS.Marked.Shell
end
