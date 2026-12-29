import LoopTimeRankHankel
/-!
# Every interpolation row has a positive physical time and a common limit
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

open BoxControl (unit)

def date (j : ℕ) : ℝ≥0 := 1/3+1/3+j
lemma date_pos (j : ℕ) : 0 < date j := by unfold date; positivity

include b in
lemma grid_time (j : ℕ) : Tendsto (fun i : Index => i.2.a * (lag i j:ℝ))
    (u : Filter Index) (𝓝 (date j:ℝ)) := by
  have g := (Bath.step_limit b.finer).mul_const ((2:ℝ)/3)
  have k := g.add (Swap.track_unit j b)
  have d : (1:ℝ)*(2/3)+((j:ℝ≥0):ℝ) = (date j:ℝ) := by
    simp only [date,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    ring
  rw [d] at k
  refine k.congr fun i => ?_
  unfold lag Bath.step
  push_cast
  ring

def clock (b : Prepared (u : Filter Index) l μ Prod.fst Prod.snd) (j : ℕ) : Delay u :=
  ⟨fun i => lag i j,date j,Eventually.of_forall fun i => by unfold lag Bath.step;positivity,
    grid_time b j⟩

include e b law A

theorem cell_limit (j : ℕ) (x y : Fin m) :
    Tendsto (fun i => cells C l i W j x y) (u : Filter Index)
      (𝓝 ⟪ω (W y),(A.flow e law).T (date j) (ω (W x))⟫_ℂ) := by
  have a := A.shift_physical e law (clock b j) (date_pos j) (W x)
  change (A.flow e law).T (date j) _ = _ at a
  rw [a,A.inner]
  simpa only [cells,Chains.observed,Chain.shift_fn,clock] using R.limit (W y) ((W x).shift (clock b j))

end Rank
end Mixed

#print axioms Mixed.Rank.date_pos
#print axioms Mixed.Rank.grid_time
#print axioms Mixed.Rank.cell_limit

end YMCS.Torus.WilsonLoop.Time
