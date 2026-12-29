import LoopTimeTileNear
/-!
# Reflection identity for all rectangular Wilson traces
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

def both (c : Cut N) (j : Axis) (s : ℕ) (x : Site N) (m n : ℕ) (U : Field N) :=
  trace (arc c.axis j s U (c.image x) n * (arc c.axis j s (c.mirror U) x m)⁻¹)

lemma arc_cont (i j : Axis) (s : ℕ) (x : Site N) (n : ℕ) :
    Continuous (fun U => arc i j s U x n) :=
  ((along_continuous _ _).mul (along_continuous _ _)).mul (along_continuous _ _).inv

include p

lemma grow (x : Site N) (m n : ℕ) : both c j s x (m+1) n =
    both c j s (Torus.step x c.axis) m (n+1) := by
  funext U
  unfold both
  rw [arc_step,arc_step,c.normal,c.normal,step_reach,mirror_end c p,c.image_back]
  exact peel _ _ _ _

lemma glue (β : ℝ) (x : Site N) (m n : ℕ) :
    (expectation β l (both c j s x m n)).re = row β l c.axis j s N (m+n) := by
  induction m generalizing x n with
  | zero =>
    rw [zero_add]
    have y : both c j s x 0 n = (rectangle (c.image x) c.axis j n s).value := by
      funext U
      rw [both,arc_zero,mirror_run c p,close]
    rw [y,start]
  | succ m ih => rw [grow c p,ih,show m+1+n=m+(n+1) by omega]

end Tile

#print axioms Tile.arc_cont
#print axioms Tile.grow
#print axioms Tile.glue

end YMCS.Torus.WilsonLoop.Time
