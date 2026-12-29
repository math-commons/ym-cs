import LoopTimeSwapClamp
/-!
# Positive-time limits identify the shifted thermal readings and physical orbit energies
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

namespace Swap
open LengthChange (Port rect)
open BoxControl (cut)
open InfiniteBox (large)
open Padding (Together)
open Chains (Chain Delay)
variable {a b r s t n m : ℕ}

open Corridor
variable (e : (u : Filter Index) ≤ tower)
variable (prep : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)
variable (law : Law l μ u C Q₀ S)

variable [CompleteSpace E] {R : Chains.Kernel l u C} {ω : Chain u → E}
variable (A : Chains.System R ω)

lemma track_unit (j : ℕ) (prep : Prepared (u : Filter Index) l μ Prod.fst Prod.snd) :
    Tendsto (fun i : Index => i.2.a * ((1+(j:ℤ)*Bath.step i.2:ℤ):ℝ))
      (u : Filter Index) (𝓝 ((j:ℝ≥0):ℝ)) := by
  have d := prep.finer.add ((Bath.step_limit prep.finer).mul_const (j:ℝ))
  rw [zero_add,one_mul] at d
  rw [NNReal.coe_natCast]
  refine d.congr fun i => ?_
  push_cast
  ring

def clock (j : ℕ) (prep : Prepared (u : Filter Index) l μ Prod.fst Prod.snd) : Delay u :=
  ⟨fun i => 1+(j:ℤ)*Bath.step i.2,j,Eventually.of_forall fun i => by
    unfold Bath.step;positivity,track_unit j prep⟩

include A e prep law

theorem positive_row (x : Chain u) (j : ℕ) (p : 0 < j) :
    Tendsto (fun i => row x C l i j) u
      (𝓝 (⟪ω x,(A.flow e law).T j (ω x)⟫_ℂ).re) := by
  let z := clock j prep
  have d : 0 < z.date := by change 0 < (j:ℝ≥0);positivity
  have y := A.shift_physical e law z d x
  change (A.flow e law).T j (ω x) = _ at y
  rw [y,A.inner]
  have q := (Complex.continuous_re.tendsto _).comp (R.limit x (x.shift z))
  simpa only [row,window,Function.comp_def,Chains.observed,Chain.shift_fn,z,clock] using q

theorem positive_bend (x : Chain u) (j : ℕ) (p : 0 < j) :
    Tendsto (fun i => secondDifference (row x C l i) j) u
      (𝓝 (CommonTime.energy (A.flow e law) (ω x) j)) := by
  rw [CommonTime.energy_step,CommonTime.gradient,CommonTime.gradient]
  have b := positive_row e prep law A x (j+1) (by omega)
  exact ((positive_row e prep law A x j p).sub b).sub
    (b.sub (positive_row e prep law A x (j+2) (by omega)))

end Swap
end Mixed

#print axioms Mixed.Swap.track_unit
#print axioms Mixed.Swap.positive_row
#print axioms Mixed.Swap.positive_bend

end YMCS.Torus.WilsonLoop.Time
