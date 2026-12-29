import LoopTimeRankLagLimit
/-!
# Even rows converge to squared physical norms at arbitrary integer times plus one third
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rank
open BoxControl (cut full arm)
open InfiniteBox (periods large sheet)
open Chains (Chain Delay)
variable {m n r d : ℕ}

variable (e : (u : Filter Index) ≤ tower)
    (b : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)
variable (law : Law l μ u C Q₀ S)
variable [CompleteSpace E] {R : Chains.Kernel l u C} {ω : Chain u → E}
variable (A : Chains.System R ω) (W : Fin m → Chain u)

open CommonTime

lemma half_date (j : ℕ) : date (2*j) = (j+1/3 : ℝ≥0) + (j+1/3 : ℝ≥0) := by
  unfold date
  push_cast
  ring

omit [CompleteSpace E] in
lemma packed_norm (D : Flow E) (V : Fin m → E) (z : Fin m → ℂ) (j : ℕ) :
    InfiniteBox.quad (fun x y => ⟪V y,D.T (date (2*j)) (V x)⟫_ℂ) z =
      ‖D.T (j+1/3) (∑ i, z i • V i)‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),D.symm,← D.law,← half_date]
  simp only [map_sum,map_smul]
  simp only [inner_sum,sum_inner,Finset.mul_sum,inner_smul_right,inner_smul_left]
  unfold InfiniteBox.quad
  refine congrArg Complex.re (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  ring

include e b law A in
lemma even_limit {Z : Index → Fin m → ℂ} {z : Fin m → ℂ}
    (h : Tendsto Z (u : Filter Index) (𝓝 z)) (j : ℕ) :
    Tendsto (fun i => values C l i W (Z i) (2*j)) (u : Filter Index)
      (𝓝 (‖(A.flow e law).T (j+1/3) (∑ i, z i • ω (W i))‖^2)) := by
  rw [← packed_norm (A.flow e law) (fun x => ω (W x)) z j]
  exact InfiniteBox.quad_limit (A:=fun i => cells C l i W (2*j)) h (cell_limit e b law A W (2*j))

end Rank
end Mixed

#print axioms Mixed.Rank.half_date
#print axioms Mixed.Rank.packed_norm
#print axioms Mixed.Rank.even_limit

end YMCS.Torus.WilsonLoop.Time
