import LoopTimeTileEntries
/-!
# Hankel positivity in the first side length at every fixed second side length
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

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

variable (c : Cut N) (d : EvenBox N) (b : 1 ≤ β)
variable (p : j ≠ c.axis) (l s : ℕ)

open Bar (Ind)
variable {ι : Type} [Fintype ι]
include d b p

theorem hankel (f : ι → ℕ) (v : ∀ x, f x ≤ c.width) :
    ∃ A : ι → ι → ℂ, LinkRP.formPositive A ∧
      ∀ x y, (A x y).re = 2 * row β l c.axis j s N (f x + f y) := by
  let A (z : Ind) (x y : ι) := expectation β l (term c j s z (f y) (f x))
  have pos (z : Ind) : LinkRP.formPositive (A z) := by
    refine Bar.plain (l:=l) c d b (fun x => entry c j s z (f x)) (fun x => entry_cont c s _ _) ?_
    intro x B U V
    have h : c.height c.origin = 0 := by simp [Cut.height,Cut.coord,Cut.origin]
    rw [entry,entry,near c p B U V _ _ _ (by rw [h,zero_add];exact v x)]
  refine ⟨fun x y => ∑ z, A z x y,?_,?_⟩
  · intro g
    simp only [mul_sum]
    refine le_trans (sum_nonneg (s:=Finset.univ) (fun z _ => pos z g)) (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact sum_congr rfl fun x _ => Finset.sum_comm
  intro x y
  dsimp only [A]
  rw [average,Complex.mul_re,glue c p,add_comm (f y)]
  simp


end Tile

#print axioms Tile.hankel

end YMCS.Torus.WilsonLoop.Time
