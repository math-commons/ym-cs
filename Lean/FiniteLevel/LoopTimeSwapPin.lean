import LoopTimeRectLink
/-!
# Moving a spatial contour between two time periods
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Swap
open LengthChange (Port rect)
open BoxControl (cut)
open InfiniteBox (large)
open Padding (Together)
open Chains (Chain Delay)
variable {a b r s t n m : ℕ}

def pin (r : ℕ) : Site (rect a b t t) →+ Site (rect a b r r) where
  toFun x := Plane.join (x 0,x 1) 0
  map_zero' := by funext j; fin_cases j <;> rfl
  map_add' x y := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · exact (add_zero _).symm

lemma pin_single (r : ℕ) (j : Axis) (p : j ≠ 2) :
    pin (a:=a) (b:=b) (t:=t) r (Pi.single j 1) = Pi.single j 1 := by
  funext i
  fin_cases j <;> fin_cases i <;> first | exact (p rfl).elim | simp [pin,Plane.join]
  all_goals rfl

lemma pin_shift (r : ℕ) (j : Dir) (p : j.1 ≠ 2) (U : Field (rect a b t t))
    (V : Field (rect a b r r)) :
    pin r ((links U).shift j) = (links V).shift j := by
  simp only [links]
  split <;> simp only [map_neg,pin_single _ _ p]

def resize (r : ℕ) (C : Spatial (rect a b t t)) : Spatial (rect a b r r) where
  point := pin r C.point
  word := C.word
  closed := by
    have h := congrArg (pin r) C.closed
    rw [Links.endAt,map_add,map_list_sum] at h
    rw [Links.endAt]
    refine Eq.trans (congrArg (_ + ·) ?_) h
    refine congrArg List.sum ?_
    rw [List.map_map]
    exact List.map_congr_left fun j p => (pin_shift _ _ (C.flat _ p) _ _).symm
  at_zero := rfl
  flat := C.flat

lemma pin_fill (r : ℕ) (j : Axis) (x : Site (rect a b t t)) (X : Plane.Links (rect a b t t)) :
    Spatial.fill (N:=rect a b r r) X (pin r x,j) = Spatial.fill (N:=rect a b t t) X (x,j) := by
  unfold Spatial.fill
  split <;> rfl

lemma pin_along (r : ℕ) (x : Site (rect a b t t)) (X : Plane.Links (rect a b t t))
    (v : List Dir) (p : ∀ j ∈ v, j.1 ≠ 2) :
    (links (Spatial.fill (N:=rect a b r r) X)).along (pin r x) v =
    (links (Spatial.fill (N:=rect a b t t) X)).along x v := by
  induction v generalizing x with
  | nil => rfl
  | cons j v h =>
    have g := p j List.mem_cons_self
    have y : (links (Spatial.fill (N:=rect a b r r) X)).U (pin r x) j =
        (links (Spatial.fill (N:=rect a b t t) X)).U x j := by
      simp only [links]
      split
      · rw [← pin_single (a:=a) (b:=b) (t:=t) r j.1 g,← map_sub,pin_fill]
      rw [pin_fill]
    rw [Links.along,Links.along,y,← pin_shift _ _ g
      (Spatial.fill (N:=rect a b t t) X),← map_add,h _ (fun j q => p _ (List.mem_cons_of_mem _ q))]

lemma resized (r : ℕ) (C : Spatial (rect a b t t)) (X : Plane.Links (rect a b t t)) :
    (resize r C).eval X = C.eval X := by
  simp only [Spatial.eval,Contour.value,Contour.hol,resize,pin_along _ _ _ C.word C.flat]

end Swap
end Mixed

#print axioms Mixed.Swap.pin
#print axioms Mixed.Swap.pin_single
#print axioms Mixed.Swap.pin_shift
#print axioms Mixed.Swap.resize
#print axioms Mixed.Swap.pin_fill
#print axioms Mixed.Swap.pin_along
#print axioms Mixed.Swap.resized

end YMCS.Torus.WilsonLoop.Time
