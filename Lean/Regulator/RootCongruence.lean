import RootMetric

open Matrix Finset Filter Topology
open scoped Classical
namespace YMCS.Jacobian
noncomputable section
open AbsoluteSeries SpatialCost KernelRows
variable {I M : Type} [Fintype I] [AddCommMonoid M]
  {g : Geometry I M} {X Y Z : Matrix I I (A M)} {q e : ℝ}

open Evaluation
variable [DecidableEq I]

theorem normalize {L Q : Matrix I I (A M)} (t : Tendsto (approx X) atTop (𝓝 L))
    (b : (1-L)*Q = 1) (v : Value M) (H : Matrix I I ℂ)
    (a : (read v X)ᵀ * H = H * read v X) :
    (read v Q)ᵀ * (H * (1-read v X)) * read v Q = H := by
  let f : Matrix I I (A M) →ₐ[ℝ] Matrix I I ℂ := (evaluate v).mapMatrix
  have c := congrArg f b
  have z := congrArg f (square t)
  simp only [map_mul,map_sub,map_one] at c z
  change (1-read v L)*read v Q = 1 at c
  change (1-read v L)*(1-read v L) = 1-read v X at z
  rw [← z,← mul_assoc H,← symmetric_limit v H t a,mul_assoc _ _ (read v Q),
    mul_assoc _ _ (read v Q),c,mul_one,← mul_assoc,← transpose_mul,c,transpose_one,one_mul]

def Correction (g : Geometry I M) (X : Matrix I I (A M)) (q : ℝ) : Prop :=
  ∃ L Q, Rows g L q ∧ Rows g (Q-1) (2*q) ∧ Rows g Q 2 ∧
    (1-L)*(1-L) = 1-X ∧ (1-L)*Q = 1 ∧ Q*(1-L) = 1 ∧
    ∀ v : Value M, ∀ H : Matrix I I ℂ, (read v X)ᵀ * H = H * read v X →
      (read v Q)ᵀ * (H * (1-read v X)) * read v Q = H

theorem correction (h : Rows g X q) (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    Correction g X q := by
  obtain ⟨L,t,w⟩ := converge h lo hi
  obtain ⟨Q,b,c,d⟩ := TraceSeries.resolvent_rows w lo hi
  refine ⟨L,Q,w,?_,d,square t,c,b,normalize t c⟩
  rw [mul_sub,mul_one,sub_eq_iff_eq_add] at b
  rw [b,add_sub_cancel_left]
  exact product d w lo

end
end YMCS.Jacobian
