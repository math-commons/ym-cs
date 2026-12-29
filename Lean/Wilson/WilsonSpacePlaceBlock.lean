import WilsonSpacePlaceTightness
import WilsonPlaceMove
/-!
# Centered spatial covariance at every lattice time is positive definite
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time
variable {N : Shape} {β : ℝ} {a k : ℕ} {t : ℤ}


def spatial (β : ℝ) (k a : ℕ) (t : ℤ) (v : Plane.Base N) : ℂ :=
  across β k (atPlace v a) (boxSquare N a) t - 1

theorem square_positive (e : EvenBox N) (f : 1 ≤ β)
    (g : shapeMean β k (boxSquare N a).toContour ≠ 0)
    (h : 0 ≤ t) (l : t < (N 2).val) :
    LinkRP.formPositive (fun x y : Plane.Base N => spatial β k a t (x-y)) := by
  obtain ⟨j,b⟩ := Countable.exists_injective_nat (Plane.Base N)
  let C := fun i => atPlace (Function.invFun j i) a
  have n (x : Plane.Base N) : shapeMean β k (C (j x)).toContour ≠ 0 :=
    (placed_mean _ _).trans_ne g
  have u := center (mixedVacuum e f C j (fun _ => t/2)
    (d:=t%2) (by omega) (fun _ => ⟨by omega,by omega⟩) n)
  rw [show t/2+t/2+t%2=t by omega] at u
  unfold spatial
  simpa only [C,Function.leftInverse_invFun b _,displacement] using u

theorem spatial_origin (e : EvenBox N) (f : 1 ≤ β) :
    (spatial β k a t (0:Plane.Base N)).re = normAt β k (boxSquare N a) t - 1 := by
  rw [spatial,place_origin,Complex.sub_re,Complex.one_re,across_re e f]

#print axioms square_positive
#print axioms spatial_origin
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
