import SourceMatrix
/-!
# Volume-independent expansion bounds for every oriented clover leaf
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Cost
variable {P Q : Field N → ℂ} {x y : ℝ}

open Matrix

lemma path_cost (v : Site N) (i : Axis) (s : Bool) :
    PathCost (fun U => Torus.path U v i s) 1 := by
  cases s
  · exact onePath N
  · exact (link (back v i true,i)).inv

lemma face_cost (v : Site N) (i j : Axis) :
    PathCost (fun U => face U v i j) 8 := by
  have t := (((link (v,i)).join (link (Torus.step v i,j))).join
    (link (Torus.step v j,i)).inv).join (link (v,j)).inv
  norm_num at t
  exact t

lemma leaf_cost (v : Site N) (i j : Axis) (s t : Bool) :
    PathCost (fun U => leaf U v i j s t) 128 := by
  have p := (path_cost v j t).join (path_cost (back v j t) i s)
  have z := (p.join (face_cost (back (back v j t) i s) i j)).join p.inv
  norm_num only at z
  exact z

lemma sine_cost (v : Site N) (i j : Axis) (s t : Bool) :
    Entries (fun U => leafSine (leaf U v i j s t)) 256 := by
  have z := leaf_cost v i j s t
  intro a b
  rw [show (256:ℝ) = 128 + 128 by norm_num]
  exact (z.direct a b).sub (z.reverse a b)

lemma clover_cost (v : Site N) (i : Axis) : Entries (fun U => clover U v i) 128 := by
  intro a b
  let s := fun u w => sine_cost v (i+1) (i+2) u w a b
  have z := ((s true true).add (s true false)).add ((s false true).add (s false false))
  have h := (scalar N ((8*Complex.I)⁻¹)).mul z
  simp only [clover,Fintype.sum_bool,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  apply h.mono
  norm_num [norm_mul]

lemma Y_cost (v : Site N) (p : Torus.Label) {β : ℝ} (b : 0 ≤ β) :
    Cost (fun U => Y β U v p) (32768*β) := by
  have h := (scalar N ((β:ℂ)/2)).mul
    ((clover_cost v p.val.1).product (clover_cost v p.val.2)).tr
  apply h.mono
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b]
  norm_num
  linarith

end Cost

end SiteCut

#print axioms SiteCut.Cost.path_cost
#print axioms SiteCut.Cost.face_cost
#print axioms SiteCut.Cost.leaf_cost
#print axioms SiteCut.Cost.sine_cost
#print axioms SiteCut.Cost.clover_cost
#print axioms SiteCut.Cost.Y_cost

end FiveBox
end YMCS.Marked.FiniteLevel
