import LoopTimeChargeCompression
import LoopTimeTileTower
/-!
# Physical scaling on cubic schedules, including matched thermal boxes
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

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

structure Cubic (G : Grid I) : Prop where
  space : ∀ j, (G.box j 1).val = (G.box j 2).val
  scale : ∀ j, G.beta j = 4 / G.mesh j

lemma Cubic.larger (u : Cubic G) (d : G.Grows f) : Tendsto (lengthOverBeta G) f atTop := by
  have h := d.long.atTop_mul_const (by norm_num : (0:ℝ)<1/4)
  refine h.congr fun j => ?_
  rw [lengthOverBeta,u.space,u.scale,Grid.period,div_div_eq_mul_div]
  ring

lemma Cubic.finer (u : Cubic G) (d : G.Grows f) : Tendsto G.beta f atTop := by
  have t : Tendsto G.mesh f (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨d.fine,d.pos⟩
  exact ((tendsto_inv_nhdsGT_zero.comp t).const_mul_atTop
    (by norm_num : (0:ℝ)<4)).congr fun j => by simp [u.scale,div_eq_mul_inv]

lemma series_cubic (L : I → ℕ) (W : I → Mesh 1) (C : Bath.Choices L W) :
    Cubic (Bath.series L W C) := by
  refine ⟨fun _ => rfl,fun j => ?_⟩
  change beta 1 (W j).a = 4 / (W j).a
  simp [beta]

end Charge

#print axioms Charge.Cubic.larger
#print axioms Charge.Cubic.finer
#print axioms Charge.series_cubic

end YMCS.Torus.WilsonLoop.Time
