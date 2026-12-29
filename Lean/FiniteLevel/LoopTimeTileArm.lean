import LoopTimeTileEdges
/-!
# An open rectangular arc and its Wilson loop after closing the base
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

def arc (i j : Axis) (s : ℕ) (U : Field N) (x : Site N) (n : ℕ) :=
  run i U x n * run j U (reach i x n) s * (run i U (reach j x s) n)⁻¹

lemma arc_zero (i j : Axis) (s : ℕ) (U : Field N) (x : Site N) :
    arc i j s U x 0 = run j U x s := by simp [arc,run_zero,reach_zero]

lemma arc_step (i j : Axis) (s : ℕ) (U : Field N) (x : Site N) (n : ℕ) :
    arc i j s U x (n+1) =
      U (x,i) * arc i j s U (Torus.step x i) n * (U (reach j x s,i))⁻¹ := by
  unfold arc
  rw [succ,succ,plus,step_reach,_root_.mul_inv_rev]
  simp only [mul_assoc]

lemma unit (i j : Axis) (U : Field N) (x : Site N) (n : ℕ) :
    arc i j 1 U x n = Bar.staple i j U x n := by
  induction n generalizing x with
  | zero => rw [arc_zero,succ,run_zero,mul_one];rfl
  | succ n h =>
    rw [arc_step,h,Bar.staple.eq_2]
    simp [reach,Torus.step]

lemma close (i j : Axis) (s : ℕ) (U : Field N) (x : Site N) (n : ℕ) :
    trace (arc i j s U x n * (run j U x s)⁻¹) = (rectangle x i j n s).value U := by
  rw [Contour.value,rect];rfl

lemma flip (i j : Axis) (s : ℕ) (U : Field N) (x : Site N) (n : ℕ) :
    (rectangle x i j n s).value U = (rectangle x j i s n).value U := by
  have h : (rectangle x i j n s).hol U = ((rectangle x j i s n).hol U)⁻¹ := by
    rw [rect,rect];group
  rw [Contour.value,Contour.value,h]
  change Matrix.trace ((rectangle x j i s n).hol U).valᴴ / 2 = _
  rw [trace_conjTranspose,real_trace]

lemma narrow (i j : Axis) (x : Site N) (n : ℕ) :
    (rectangle x i j n 1).value = Bar.closed i j x n := by
  funext U
  rw [← close,unit,succ,run_zero,mul_one]
  rfl

end Tile

#print axioms Tile.arc_zero
#print axioms Tile.arc_step
#print axioms Tile.unit
#print axioms Tile.close
#print axioms Tile.flip
#print axioms Tile.narrow

end YMCS.Torus.WilsonLoop.Time
