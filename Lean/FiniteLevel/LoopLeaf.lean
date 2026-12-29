import LoopGeometry
/-!
# The four based clover leaves as explicit closed words
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

def lasso (x : Site N) (p : List Dir) (D : Contour N)
    (hit : (links (1 : Field N)).endAt x p = D.point) : Contour N where
  point := x
  word := p ++ D.word ++ (links (1 : Field N)).backward p
  closed := by
    rw [Contour.endpoint,Contour.endpoint,hit,D.closed,← hit]
    exact ((links (1 : Field N)).reverse_along x p).2

lemma lasso_hol (x : Site N) (p : List Dir) (D : Contour N)
    (hit : (links (1 : Field N)).endAt x p = D.point) (U : Field N) :
    (lasso x p D hit).hol U = (links U).along x p * D.hol U * ((links U).along x p)⁻¹ := by
  have h : (links U).endAt x p = D.point := hit
  change (links U).along x (p ++ D.word ++ (links U).backward p) = _
  rw [Links.join,Links.join,Contour.endpoint,h,D.closes]
  have e := ((links U).reverse_along x p).1
  rw [h] at e
  rw [e]
  rfl

lemma lasso_value (x : Site N) (p : List Dir) (D : Contour N)
    (hit : (links (1 : Field N)).endAt x p = D.point) (U : Field N) :
    (lasso x p D hit).value U = D.value U := by
  rw [Contour.value,lasso_hol]
  exact congrArg (· / 2) (conjugated_trace _ _)

def arm (i : Axis) (s : Bool) : List Dir := if s then [(i,true)] else []

lemma arm_at (U : Field N) (x : Site N) (i : Axis) (s : Bool) :
    (links U).endAt x (arm i s) = back x i s := by
  cases s <;> simp [arm,back,Links.endAt,links,sub_eq_add_neg]

lemma arm_hol (U : Field N) (x : Site N) (i : Axis) (s : Bool) :
    (links U).along x (arm i s) = path U x i s := by
  cases s <;> simp [arm,back,path,Links.along,links]

def petal (x : Site N) (i j : Axis) (s t : Bool) : Contour N :=
  lasso x (arm j t ++ arm i s) (plaquette (back (back x j t) i s) i j) (by
    rw [Contour.endpoint,arm_at,arm_at]
    rfl)

lemma petal_hol (x : Site N) (i j : Axis) (s t : Bool) (U : Field N) :
    (petal x i j s t).hol U = leaf U x i j s t := by
  rw [petal,lasso_hol,plaquette_hol,Links.join,arm_at,arm_hol,arm_hol]
  rfl

#print axioms lasso_hol
#print axioms lasso_value
#print axioms arm_at
#print axioms arm_hol
#print axioms petal_hol

end YMCS.Torus.WilsonLoop
