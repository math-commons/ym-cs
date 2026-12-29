import LoopTimeTileLocalized
/-!
# The fixed-torus comparison for arbitrary sided tori using a physical time gap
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

variable {I : Type} {f : Filter I} {W : I → Shape} {B : I → ℝ} {P : Period}
    {n₀ m₀ : I → ℕ} {δ : ℝ}
    (d : Physical.Family f W B P) (l : ℕ)

include d in
theorem fixed (x : 0 < δ) (y : δ < P 2)
    (F : ∀ i, Plane.Links (W i) → ℂ)
    (L : ∀ i, Strips.History (W i))
    (z : ∀ᶠ i in f, Spare (Strips.depth (B i) δ) (L i))
    (h : ∀ᶠ i in f, Covered (F i) (n₀ i) (m₀ i))
    (t : Tendsto (fun i => (n₀ i:ℝ) * m₀ i / B i) f (𝓝 0)) :
    Tendsto (fun i => observable (B i) l (F i) (L i)) f (𝓝 0) := by
  have e := Strips.shorter d x
  have k := Strips.ambient d x y
  have g := Strips.longer d x y
  obtain ⟨C,c,p⟩ := Strips.weight_bound l e k g
  obtain ⟨D,q⟩ := prices (show (0:ℝ)<1 by norm_num)
  have a := ((t.const_mul (64 * Real.exp (Mirror.fee l D))).mul_const C).sqrt
  rw [mul_zero,zero_mul,Real.sqrt_zero] at a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ a
  filter_upwards [e.prepaid,g.parity,p,h,z,Strips.legal_cut d x y] with i j b w r s u
  apply Real.le_sqrt_of_sq_le
  refine (localized (Strips.restores u) j b q l r s).trans (mul_le_mul_of_nonneg_left w ?_)
  have : 0 < B i := lt_of_lt_of_le (by norm_num) j.2.1
  positivity

end Tile

#print axioms Tile.fixed

end YMCS.Torus.WilsonLoop.Time
