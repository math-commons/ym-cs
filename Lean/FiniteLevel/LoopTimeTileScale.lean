import LoopTimeTileNorm
/-!
# Rectangular defects vanish at sublinear lattice area without a perimeter requirement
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

variable {I : Type} {G : Grid I} {f : Filter I} {x : ∀ i, Plane.Base (G.box i)}
variable {a b : I → ℕ} {r t : ℕ} {Q : ProbabilityMeasure TraceBox}

open Vacuum.Forest LocalDet Near

structure Small (G : Grid I) (f : Filter I) (a b : I → ℕ) : Prop where
  fits : ∀ᶠ i in f, a i ≤ (G.box i 0).val ∧ b i ≤ (G.box i 1).val
  scale : Tendsto (fun i => (a i:ℝ)*b i / G.beta i) f (𝓝 0)

variable (d : G.Grows f) (p : G.Spacing f)
include d p

theorem narrow_limit (h : Small G f a b) (l : ℕ) (x : ∀ i, Plane.Base (G.box i)) :
    Tendsto (fun i => expectation (G.beta i) l (Spatial.box (x i) (a i) (b i)).value) f (𝓝 1) := by
  obtain ⟨D,g⟩ := prices (show (0:ℝ)<1 by norm_num)
  have v := h.scale.const_mul (32*Real.exp (Mirror.fee l D))
  rw [mul_zero] at v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ v
  filter_upwards [d.even,d.regime p,h.fits] with i k w j
  exact norm_area k w.1 g (Mirror.fund g (l:ℤ) w.2)
    (by decide : (0:Axis) ≠ 1) (Plane.join (x i) 0) _ _ j.1 j.2

theorem label_limit (h : Small G f a b) (l : ℕ)
    (z : ∀ᶠ i in f, G.loops i r = Spatial.box (x i) (a i) (b i)) :
    Tendsto (fun i => expectation (G.beta i) l (G.loops i r).value) f (𝓝 1) :=
  (narrow_limit d p h l x).congr' (z.mono fun _ u => by rw [← u])

end Tile

#print axioms Tile.narrow_limit
#print axioms Tile.label_limit

end YMCS.Torus.WilsonLoop.Time
