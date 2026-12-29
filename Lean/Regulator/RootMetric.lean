import RootExistence

open Matrix Finset Filter Topology
open scoped Classical
namespace YMCS.Jacobian
noncomputable section
open AbsoluteSeries SpatialCost KernelRows
variable {I M : Type} [Fintype I] [AddCommMonoid M]
  {g : Geometry I M} {X Y Z : Matrix I I (A M)} {q e : ℝ}

open Evaluation
variable (v : Value M) (H : Matrix I I ℂ) [DecidableEq I]

def read (X : Matrix I I (A M)) := X.map (evaluate v)

lemma symmetric_iterate (a : (read v X)ᵀ * H = H * read v X) (n : ℕ) :
    (read v (approx X n))ᵀ * H = H * read v (approx X n) := by
  let f : Matrix I I (A M) →ₐ[ℝ] Matrix I I ℂ := (evaluate v).mapMatrix
  change (f X)ᵀ * H = H * f X at a
  change (f (approx X n))ᵀ * H = H * f (approx X n)
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    rw [approx,map_smul,map_add,map_mul,transpose_smul,smul_mul_assoc,mul_smul_comm,
      transpose_add,transpose_mul,add_mul,mul_add,a,mul_assoc,ih,← mul_assoc,ih,mul_assoc]

theorem symmetric_limit {L : Matrix I I (A M)} (t : Tendsto (approx X) atTop (𝓝 L))
    (a : (read v X)ᵀ * H = H * read v X) :
    (1 - read v L)ᵀ * H = H * (1 - read v L) := by
  have c : Continuous (read v (I := I)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (test v).continuous.comp ((continuous_apply j).comp (continuous_apply i))
  have w := (c.tendsto _).comp t
  have tr : Continuous (fun x : Matrix I I ℂ => xᵀ) :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)
  have r : (read v L)ᵀ * H = H * read v L :=
    tendsto_nhds_unique_of_eventuallyEq
      (((tr.tendsto _).comp w).mul tendsto_const_nhds) (tendsto_const_nhds.mul w)
      (Eventually.of_forall (symmetric_iterate v H a))
  rw [transpose_sub,transpose_one,sub_mul,mul_sub,one_mul,mul_one,r]

end
end YMCS.Jacobian
