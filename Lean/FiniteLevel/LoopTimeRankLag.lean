import LoopTimeRankCoeff
/-!
# An offset by two thirds of a physical unit makes the last row match exactly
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

open Corridor
open BoxControl (unit)
variable (C : Family) (l : ℕ) (i : Index) (W : Fin m → Chain u)

def lag (i : Index) (k : ℕ) : ℤ := 1+2*unit i.2+(k:ℤ)*Bath.step i.2
def cells (k : ℕ) (x y : Fin m) :=
  site l i ((W y).fn C l i) (tr (lag i k) ((W x).fn C l i))

def values (z : Fin m → ℂ) (k : ℕ) := InfiniteBox.quad (cells C l i W k) z

lemma end_stamp (p : 0 < i.1) : lag i (2*i.1) = front i + (1+front i) := by
  unfold front lag
  rw [scale i p]
  push_cast
  ring

lemma wide (p : 0 < i.1) (z : Fin m → ℂ) :
    values C l i W z (2*i.1) = wideForm C l W i z := by
  apply congrArg (fun B => InfiniteBox.quad B z)
  funext x y
  rw [cells,end_stamp i p]
  exact (Chains.link_shift l (front i) ((W y).continuous C l i) ((W x).continuous C l i)).symm

lemma bounds (k : ℕ) (h : k+2 ≤ 2*i.1) (j : Fin 2) :
    0 ≤ lag i k/2 + (j.val:ℤ)*Bath.step i.2 ∧
    lag i k/2 + (j.val:ℤ)*Bath.step i.2 ≤ 1+((i.1:ℤ)+2)*Bath.step i.2 := by
  have b : 0 ≤ Bath.step i.2 := by unfold Bath.step; positivity
  have d : (unit i.2:ℤ) ≤ Bath.step i.2 := by unfold Bath.step;omega
  have c : (k:ℤ)*Bath.step i.2 ≤ 2*((i.1:ℤ)*Bath.step i.2) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by omega) b
  have v := mul_le_mul_of_nonneg_right (show (j.val:ℤ) ≤ 1 by omega) b
  rw [one_mul] at v
  unfold lag
  rw [add_mul]
  exact ⟨by positivity,by omega⟩

end Rank
end Mixed

#print axioms Mixed.Rank.end_stamp
#print axioms Mixed.Rank.wide
#print axioms Mixed.Rank.bounds

end YMCS.Torus.WilsonLoop.Time
