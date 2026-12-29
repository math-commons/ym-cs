import LoopTimeTileCross
/-!
# Vanishing with arbitrary two-sided histories at fixed comparable side lengths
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
open Vacuum.Forest LocalDet Near
open Strips (board)

variable {I : Type} {f : Filter I} {a₀ a₁ u v n₀ m₀ : I → ℕ}
    {B : I → ℝ} {P Q R : Period}
    (l : ℕ)
    (e : Physical.Family f (board a₀ a₁ u u) B P)
    (d : Physical.Family f (board a₀ a₁ u v) B Q)
    (g : Physical.Family f (board a₀ a₁ v v) B R)

include e d g
theorem across_limit
    (F : ∀ i, Plane.Links (board a₀ a₁ u u i) → ℂ)
    (L : ∀ i, Strips.History (board a₀ a₁ u v i))
    (z : ∀ᶠ i in f, Strips.behind (u i) (L i))
    (h : ∀ᶠ i in f, Covered (F i) (n₀ i) (m₀ i))
    (t : Tendsto (fun i => (n₀ i:ℝ) * m₀ i / B i) f (𝓝 0)) :
    Tendsto (fun i => across (B i) l (F i) (L i)) f (𝓝 0) := by
  obtain ⟨C,c,p⟩ := Strips.weight_bound l e d g
  obtain ⟨D,q⟩ := prices (show (0:ℝ)<1 by norm_num)
  have y := ((t.const_mul (64 * Real.exp (Mirror.fee l D))).mul_const C).sqrt
  rw [mul_zero,zero_mul,Real.sqrt_zero] at y
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ y
  filter_upwards [e.prepaid,g.parity,p,h,z] with i a b w j k
  apply Real.le_sqrt_of_sq_le
  refine (cross a b q l j k).trans (mul_le_mul_of_nonneg_left w ?_)
  have : 0 < B i := lt_of_lt_of_le (by norm_num) a.2.1
  positivity

end Tile

#print axioms Tile.across_limit

end YMCS.Torus.WilsonLoop.Time
