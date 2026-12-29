import CloverShellWordStep
/-! Use the shifted product under the positive pure law to eliminate any auxiliary half-box ratio from the signed moment bound. -/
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

theorem signed_square_cost (g : 0 ≤ β) (k : ℤ) (b : Continuous f) :
    ‖expectation β k f‖^2 ≤ ratio N β k ^ 2 * power β f := by
  rw [signed g,← weight_power g]
  exact Replicas.schwarz β (weight_cont N β k) b

theorem signed_change_cost (g : 0 ≤ β) (k : ℤ) (b : Continuous f) :
    ‖expectation β k f - expectation β 0 f‖^2 ≤ (ratio N β k ^ 2 - 1) * power β f := by
  have t := Replicas.schwarz β (f:=fun U => weight N β k U - 1)
    ((weight_cont N β k).sub continuous_const) b
  rw [weight_residual g] at t
  simp only [sub_mul,one_mul] at t
  rw [avg_sub (f:=fun U => weight N β k U * f U) ((weight_cont N β k).mul b) b,
    ← signed g] at t
  simpa only [sub_mul,one_mul] using t

lemma signed_raw (g : 0 < β) (t : FaceControl N β 0 C) (k : ℤ) (v : 0 ≤ B)
    (j : PairHeat N β k B) (hn : 1 ≤ n) (p : Fin n → Label) (x : Fin n → Site N) :
    ‖expectation β k (shifted β p x (fun i => target β k (p i) (x i)))‖^2 ≤
      ratio N β k ^ 2 * momentBound 1 (2*ratio N β k*B) C (n+n) := by
  have z := ratio_pos g.le k N
  refine (signed_square_cost g.le k (shifted_cont _ _ _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left (double_cost g t (by positivity) hn p x _
    (fun i => target_heat g.le j _ _)) (sq_nonneg _)

end YMCS.Marked.Shell
end
