import LoopTimeTileTape
/-!
# Mesoscopic shifts at sublinear winding area, uniformly in all other winding insertions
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

variable {I : Type} {G : Grid I} {f : Filter I} (d : G.Grows f) (p : G.Spacing f)
    (l : ℕ) (a : Fin 2) (t : ∀ i, Stamp (G.box i)) (u : I → Tape ℤ)
open Vacuum.Forest LocalDet Near

lemma variation_nonneg (β : ℝ) (l : ℕ) (F H : Field N → ℂ) : 0 ≤ variation β l F H :=
  le_trans (sq_nonneg _) (le_max_left _ _)

include d p in
theorem winding_limit (s : I → ℕ) (fits : ∀ᶠ i in f, s i ≤ (G.box i 2).val)
    (small : Tendsto (fun i => (G.box i a.castSucc).val * (s i:ℝ) / G.beta i) f (𝓝 0)) :
    Tendsto (fun i => variation (G.beta i) l (moved a (t i) (s i)) (watches a (u i))) f (𝓝 0) := by
  obtain ⟨D,g⟩ := prices (show (0:ℝ)<1 by norm_num)
  have v := small.const_mul (16*Real.exp (Mirror.fee l D))
  rw [mul_zero] at v
  refine squeeze_zero' (Eventually.of_forall fun _ => variation_nonneg _ _ _ _) ?_ v
  filter_upwards [d.even,d.regime p,fits] with i k w j
  exact tape_shift k w.1 g (Mirror.fund g (l:ℤ) w.2) a (t i) (u i) _ j

end Tile

#print axioms Tile.variation_nonneg
#print axioms Tile.winding_limit

end YMCS.Torus.WilsonLoop.Time
