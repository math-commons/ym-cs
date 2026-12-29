import LoopTimeTileTrans
/-!
# Mirror identities and support through a half period for arbitrary widths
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

include p

lemma mirror_end (x : Site N) (s : ℕ) : c.image (reach j x s) = reach j (c.image x) s := by
  induction s generalizing x with
  | zero => simp [reach_zero]
  | succ s ih => rw [plus,plus,ih,c.image_step _ p]

lemma mirror_run (x : Site N) (s : ℕ) (U : Field N) :
    run j (c.mirror U) x s = run j U (c.image x) s := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => rw [succ,succ,ih,c.image_step _ p,c.parallel _ _ p]

lemma flat (x : Site N) (s : ℕ) : c.height (reach j x s) = c.height x := by
  rw [Cut.height,Cut.height,Cut.coord,Cut.coord,other p]

lemma near_base (B U V : Field N) (x : Site N) (s : ℕ) (h : c.height x ≤ c.width) :
    run j (c.paste B U V) x s = run j (c.paste B U U) x s := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    have q : c.height (Torus.step x j) = c.height x := by
      simp [Cut.height,Cut.coord,Torus.step,Ne.symm p]
    rw [succ,succ,c.paste_near B U V U (x,j) (by simp [Cut.inside,Cut.long,p,h]),ih _ (q.trans_le h)]

lemma near (B U V : Field N) (x : Site N) (n s : ℕ) (z : c.height x + n ≤ c.width) :
    arc c.axis j s (c.paste B U V) x n = arc c.axis j s (c.paste B U U) x n := by
  induction n generalizing x with
  | zero => rw [arc_zero,arc_zero,near_base c p _ _ _ _ _ (by omega)]
  | succ n ih =>
    rw [arc_step,arc_step,ih _ (by rw [Bar.height_next _ _ (by omega)];omega)]
    rw [c.paste_near B U V U (x,c.axis) (by simp [Cut.inside,Cut.long];omega),
      c.paste_near B U V U (reach j x s,c.axis) (by simp [Cut.inside,Cut.long,flat c p];omega)]

end Tile

#print axioms Tile.mirror_end
#print axioms Tile.mirror_run
#print axioms Tile.flat
#print axioms Tile.near_base
#print axioms Tile.near

end YMCS.Torus.WilsonLoop.Time
