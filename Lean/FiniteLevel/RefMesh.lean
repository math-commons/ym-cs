import RefQuotient
/-!
# Calibrating products of actual signed rectangle observables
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

namespace Reference
open Vacuum.Forest
variable {i j : Axis} {m n l s : ℕ} {β : ℝ}


variable {r : ℕ}

/-- All sides are measured in one common physical unit. -/
structure Pattern (r : ℕ) where
  i : Axis
  j : Axis
  axes : i ≠ j
  width : Fin r → ℕ
  height : Fin r → ℕ

namespace Pattern
variable (P : Pattern r)

def x := ∑ a, P.width a
def y := ∑ a, P.height a

/-- An even mesh. Positions can vary and the positivity result needs no separation. -/
structure Mesh where
  shape : Shape
  even : EvenBox shape
  coupling : ℝ
  half : ℕ
  start : Fin r → Site shape
  anchor : Site shape
  roomX : 2*(2*half) ≤ (shape P.i).val
  roomY : 2*(2*half) ≤ (shape P.j).val

variable {P} (M : Mesh P)

def Mesh.sample (l : ℕ) : Data :=
  let H := 2*M.half
  let rect := fun a b => expectation M.coupling l (rectangle M.anchor P.i P.j a b).value
  ⟨rect H H,rect (2*H) H,rect H (2*H),
    expectation M.coupling l (fun U =>
      ∏ k, (rectangle (M.start k) P.i P.j (H*P.width k) (H*P.height k)).value U)⟩

theorem funded (P : Pattern r) (l : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ M : Mesh P, 4 ≤ M.coupling → Real.log M.coupling ≤ LocalDet.BulkFree.volume M.shape →
    C < M.coupling → (M.sample l).denominator P.x P.y r ≠ 0 := by
  obtain ⟨C,c,h⟩ := positive l
  refine ⟨C,c,?_⟩
  intro M b v a
  have e := M.roomX
  have f := M.roomY
  have t := @h M.shape M.coupling M.even b v a P.i P.j P.axes
  have X : 2*M.half ≤ (M.shape P.i).val := by omega
  have Y : 2*M.half ≤ (M.shape P.j).val := by omega
  have A := (t X Y).2.2 M.anchor
  have B := (t e Y).2.2 M.anchor
  have D := (t X f).2.2 M.anchor
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ne_of_gt A)) (pow_ne_zero _ (ne_of_gt B)))
    (pow_ne_zero _ (ne_of_gt D))

end Pattern

#print axioms Pattern.funded

end Reference
end YMCS.Torus.WilsonLoop.Time
