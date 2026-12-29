import LoopTimeTileConclude
/-!
# Automatic period fitting for every pair of positive sublinear-area sides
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

lemma Economical.fits (q : Economical u v) (h : ∀ᶠ i in tower, 0 < u i ∧ 0 < v i) :
    Fits u v := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [q,eventually_curry_iff.mp h] with n d e
  have p := d.const_mul 4
  rw [mul_zero] at p
  have t := cubes n
  have y (j : Axis) := p.eventually_lt (t.spans j) (by positivity)
  filter_upwards [y 0,y 1,t.good,e] with w y₀ y₁ b z
  have m (j : Axis) (l : 4 * ((u (n,w):ℝ)*v (n,w)/beta 1 w.a) <
      4 / beta 1 w.a * ((Bath.cube w n j).val:ℝ)) :
      u (n,w)*v (n,w) ≤ (Bath.cube w n j).val := by
    have a : 0 < beta 1 w.a := b.2.pos
    rw [show 4 * ((u (n,w):ℝ)*v (n,w)/beta 1 w.a) =
      4 / beta 1 w.a * ((u (n,w):ℝ)*v (n,w)) by ring] at l
    have r := (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ)<4 / beta 1 w.a)).mp l
    exact_mod_cast r.le
  exact ⟨(Nat.le_mul_of_pos_right _ z.2).trans (m 0 y₀),
    (Nat.le_mul_of_pos_left _ z.1).trans (m 1 y₁)⟩

end Tile

#print axioms Tile.Economical.fits

end YMCS.Torus.WilsonLoop.Time
