import LoopTimeTileAmbient
import StripMeshes
/-!
# Spatial rectangle comparison under a change of the time count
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
open LengthChange (Port)
variable {a b r : ℕ}
variable {F : Plane.Links (LengthChange.rect a b r r) → ℂ}

variable {x : Site (LengthChange.rect a b r s)} {y : Site (LengthChange.rect a b r r)}

lemma run_same (i : Axis) (p : i ≠ 2) (X : Plane.Links (LengthChange.rect a b r s))
    (h : x 0 = y 0) (j : x 1 = y 1) (n : ℕ) :
    run i (Spatial.fill X) x n = run i (Spatial.fill (N:=LengthChange.rect a b r r) X) y n := by
  induction n generalizing x y with
  | zero => rw [run_zero,run_zero]
  | succ n ih =>
    rw [succ,succ]
    refine congrArg₂ (· * ·) ?_ (ih ?_ ?_)
    · have e : i.val < 2 := by fin_cases i <;> first | decide | exact (p rfl).elim
      rw [Spatial.fill,Spatial.fill,dif_pos e,dif_pos e]
      exact congrArg X (Prod.ext (Prod.ext h j) rfl)
    · fin_cases i <;> simp [Torus.step,h]; rfl
    · fin_cases i <;> simp [Torus.step,j]; rfl

lemma rect_same (X : Plane.Links (LengthChange.rect a b r s)) (h : x 0 = y 0)
    (j : x 1 = y 1) (n m : ℕ) :
    (rectangle x 0 1 n m).value (Spatial.fill X) = (rectangle y 0 1 n m).value (Spatial.fill X) := by
  rw [Contour.value,Contour.value,rect,rect,
    run_same 0 (by decide) X h j,
    run_same 1 (by decide) X (x:=reach 0 x n) (y:=reach 0 y n)
      (by simp [reach,h]; rfl) (by simp [reach,j]),
    run_same 0 (by decide) X (x:=reach 1 x m) (y:=reach 1 y m)
      (by simp [reach,h]) (by simp [reach,j]; rfl),
    run_same 1 (by decide) X h j]

end Tile

#print axioms Tile.run_same
#print axioms Tile.rect_same

end YMCS.Torus.WilsonLoop.Time
