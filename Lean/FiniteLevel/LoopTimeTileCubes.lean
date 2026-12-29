import LoopTimeTileOpen
import LoopTimeTowerLaws
/-!
# The matched cube family satisfies the physical mesh hypotheses at every outer index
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

lemma scale (C : Bath.Family) (i : Index) :
    (experiment C).beta i = 4 / (experiment C).mesh i := by
  change beta 1 i.2.a = 4 / i.2.a
  simp [beta]

lemma cubes (n : ℕ) : Physical.Family fine (fun w => Bath.cube w n) (fun w => beta 1 w.a)
    (fun _ => 6*(n:ℝ)+2) := by
  have t : Tendsto Mesh.a fine (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨BoxControl.shrinks,Eventually.of_forall fun w => w.pos⟩
  have j : Tendsto (fun w : Mesh 1 => beta 1 w.a) fine atTop := by
    simpa only [beta,mul_one,div_eq_mul_inv,Function.comp_apply] using
      (tendsto_inv_nhdsGT_zero.comp t).const_mul_atTop (by norm_num : (0:ℝ)<4)
  refine ⟨fun _ => by positivity,j,Eventually.of_forall fun _ => cube_even _ _,fun i => ?_⟩
  have y := (step_limit (W:=id) BoxControl.shrinks).const_mul (6*(n:ℝ)+2)
  rw [mul_one] at y
  refine y.congr fun w => ?_
  have h : (Bath.cube w n i).val = (Bath.cube w n 2).val := by fin_cases i <;> rfl
  have p : (((Bath.cube w n 2).val):ℝ) = (6*(n:ℝ)+2)*(Bath.step w:ℝ) := by
    exact_mod_cast period_count w n
  rw [h,p]
  simp only [beta,id_eq,mul_one]
  have := w.pos
  field_simp

end Tile

#print axioms Tile.scale
#print axioms Tile.cubes

end YMCS.Torus.WilsonLoop.Time
