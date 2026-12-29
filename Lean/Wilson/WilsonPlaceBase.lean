import WilsonMixedSquares
/-!
# Time-zero spatial squares at arbitrary positions and exact slide invariance
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}

open Bridge Time YMCS.Marked
open scoped ComplexOrder
variable {a' : ℕ} {y x v : Plane.Base N}


def atPlace (x : Plane.Base N) (a : ℕ) : Spatial N where
  toContour := squareLoop (Plane.join x 0) 0 1 a
  at_zero := rfl
  flat := (boxSquare N a).flat

lemma place_origin (a : ℕ) : atPlace (0:Plane.Base N) a = boxSquare N a := by
  have e : Plane.join (0:Plane.Base N) 0 = (0:Site N) := by
    funext i
    fin_cases i <;> rfl
  simp [atPlace,e,boxSquare]

lemma add_plane (x y : Plane.Base N) :
    Plane.join x 0 + Plane.join y 0 = Plane.join (x+y) 0 := by
  funext i
  fin_cases i <;> simp [Plane.join]

lemma slide_law (β : ℝ) (k : ℤ) (w : Site N) {F : Field N → ℂ} (h : Continuous F) :
    expectation β k (fun U => F (Rigid.slide w U)) = expectation β k F := by
  have r : Integrable (fun U => density β k U * F U) (prior N) :=
    ((density_continuous β k).mul h).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold expectation
  rw [← Momentum.rearranged (Rigid.slide_law w) r]
  simp only [invariant_density]

lemma slide_place (x v : Plane.Base N) (a : ℕ) (U : Field N) :
    (atPlace x a).value (Rigid.slide (Plane.join v 0) U) = (atPlace (x+v) a).value U := by
  unfold Contour.value Contour.hol
  rw [translated]
  change ((links U).along (Plane.join x 0 + Plane.join v 0) _).val.trace / 2 = _
  rw [add_plane]
  rfl

lemma at_mean (x v : Plane.Base N) (a : ℕ) :
    shapeMean β k (atPlace (x+v) a).toContour = shapeMean β k (atPlace x a).toContour := by
  simpa only [shapeMean,slide_place] using
    slide_law β k (Plane.join v 0) (atPlace x a).continuous

#print axioms atPlace
#print axioms place_origin
#print axioms slide_law
#print axioms slide_place
#print axioms at_mean
end YMCS.Torus.WilsonLoop.Profile
