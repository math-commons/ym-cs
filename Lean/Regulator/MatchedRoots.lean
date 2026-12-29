import RootComparison

open Matrix Finset Filter Topology
open scoped Classical
namespace YMCS.Jacobian
noncomputable section
open AbsoluteSeries SpatialCost KernelRows
variable {I M : Type} [Fintype I] [AddCommMonoid M]
  {g : Geometry I M} {X Y Z : Matrix I I (A M)} {q e : ℝ}

variable [DecidableEq I]
open Evaluation

def Factor (g : Geometry I M) (X Q : Matrix I I (A M)) (q : ℝ) :=
  Rows g Q 2 ∧ Rows g (Q-1) (2*q) ∧ Q*(1-X)*Q = 1 ∧
    ∀ v : Value M, ∀ H : Matrix I I ℂ, (read v X)ᵀ * H = H * read v X →
      (read v Q)ᵀ * (H * (1-read v X)) * read v Q = H

def Comparison (g : Geometry I M) (X Y : Matrix I I (A M)) (q e : ℝ) :=
  Rows g (Y-X) e ∧ Rows g (TraceSeries.logs Y - TraceSeries.logs X) (2*e) ∧
    ∃ P Q, Factor g X P q ∧ Factor g Y Q q ∧ Rows g (Q-P) (4*e)

theorem comparison (x : Rows g X q) (y : Rows g Y q) (b : Rows g (Y-X) e)
    (a : 0 ≤ e) (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    Comparison g X Y q e := by
  obtain ⟨L,P,f,c,p,l,i,j,u⟩ := correction x lo hi
  obtain ⟨T,Q,k,d,r,t,m,n,v⟩ := correction y lo hi
  have g₀ := root_change b a lo hi f k l t
  refine ⟨b,TraceSeries.log_lip x y lo hi b a,P,Q,⟨p,c,?_,u⟩,⟨r,d,?_,v⟩,
    inverse_change g₀ a p r i n⟩
  · rw [← l,← mul_assoc,j,one_mul,i]
  rw [← t,← mul_assoc,n,one_mul,m]

end
end YMCS.Jacobian
