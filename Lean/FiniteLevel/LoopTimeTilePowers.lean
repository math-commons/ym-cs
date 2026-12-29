import LoopTimeTileSizes
/-!
# Two independently growing side lengths below the linear area threshold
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

open YMCS.Marked.FiniteLevel.Flow
open Bath InfiniteBox Rigid
open BoxControl (fine)
variable {C : Bath.Family} {x : ℝ} {u v : Index → ℕ}

def side (α : ℝ) (i : Index) : ℕ := ⌊beta 1 i.2.a ^ α⌋₊

lemma side_pos {α : ℝ} (p : 0 ≤ α) : ∀ᶠ i in tower, 0 < side α i := by
  have k := ((cubes 0).escapes.comp second).eventually (eventually_ge_atTop 1)
  filter_upwards [k] with i b
  exact Nat.floor_pos.mpr (Real.one_le_rpow b p)

theorem powers {α γ : ℝ} (h : α + γ < 1) : Economical (side α) (side γ) := by
  refine Eventually.of_forall fun n => ?_
  have d := cubes n
  have x := (tendsto_rpow_neg_atTop (show 0 < 1-(α+γ) by linarith)).comp d.escapes
  refine squeeze_zero' ?_ ?_ x
  · filter_upwards [d.good] with w p
    have : 0 < beta 1 w.a := p.2.pos
    positivity
  filter_upwards [d.good] with w p
  have q : 0 < beta 1 w.a := p.2.pos
  change (side α (n,w):ℝ) * side γ (n,w) / beta 1 w.a ≤ beta 1 w.a ^ (-(1-(α+γ)))
  rw [neg_sub,Real.rpow_sub q,Real.rpow_one,Real.rpow_add q]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
      (by positivity) (by positivity)) q.le

theorem powers_fit {α γ : ℝ} (p : 0 ≤ α) (q : 0 ≤ γ) (h : α + γ < 1) :
    Fits (side α) (side γ) := (powers h).fits ((side_pos p).and (side_pos q))

end Tile

#print axioms Tile.side_pos
#print axioms Tile.powers
#print axioms Tile.powers_fit

end YMCS.Torus.WilsonLoop.Time
