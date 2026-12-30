import WSignedActivity
import CloverInversion
/-! Changing the regulator level on the original ratios of real Wilson traces. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace IntegerLevel
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (paired mean_invariant rebased_kernel)
variable {β : ℝ} {a b : ℕ} {j : ℤ}

def reading (N : Shape) (β : ℝ) (j : ℤ) (a b : ℕ) (v : Plane.Base N) (u : ℤ) :=
  relative β j (squareLoop (Plane.join v (u:ZMod (N 2).val)) 0 1 a) (squareLoop (0:Site N) 0 1 b)

lemma reverse_mean (X : Contour N) :
    shapeMean β (-j) X = conj (shapeMean β j X) := by
  simp only [shapeMean,← Complex.star_def,Reversal.conjugate_expectation,Contour.real]

lemma reverse_pair (X Y : Contour N) :
    relative β (-j) X Y = conj (relative β j X Y) := by
  simp only [Marked.Ball.Selection.relative,reverse_mean,map_div₀,map_mul]
  rw [← Complex.star_def,Reversal.conjugate_expectation]
  simp only [star_mul,Contour.real,mul_comm (Y.value _) (X.value _)]

lemma reverse_reading (j : ℤ) (v : Plane.Base N) (u : ℤ) :
    reading N β (-j) a b v u = conj (reading N β j a b v u) := reverse_pair _ _

lemma reading_eq (v : Plane.Base N) (u : ℤ) :
    reading N β k a b v u = across β k (atPlace v a) (boxSquare N b) u := by
  rw [← from_pair,reading,Marked.Ball.Selection.relative,mean_invariant,mean_invariant]
  have e (U : Field N) :
      fieldAt β k b 0 U * fieldAt β k a (Plane.join v (u:ZMod (N 2).val)) U =
      (squareLoop (Plane.join v (u:ZMod (N 2).val)) 0 1 a).value U *
      (squareLoop (0:Site N) 0 1 b).value U / (unitMean N β k a * unitMean N β k b) := by
    rw [mul_comm,fieldAt,fieldAt,div_mul_div_comm]
    rfl
  simp only [positions,e,expectation,← mul_div_assoc,integral_div]
  ring

theorem aligned_eq (j : ℤ) {u : ℤ} (e : EvenBox N) (p : 1 ≤ β)
    (i : 0 ≤ u) (g : u < (N 2).val) :
    reading N β j a a 0 u = (normAt β j.natAbs (boxSquare N a) u : ℂ) := by
  have c : reading N β (j.natAbs:ℤ) a a 0 u =
      (normAt β j.natAbs (boxSquare N a) u : ℂ) := by
    rw [reading_eq,place_origin,across_diag,normAt_eq _ e p i g]
  rcases le_total 0 j with v|v
  · rwa [Int.natCast_natAbs,abs_of_nonneg v] at c
  calc
    _ = reading N β (-(j.natAbs:ℤ)) a a 0 u := by
      rw [Int.natCast_natAbs,abs_of_nonpos v,neg_neg]
    _ = _ := by rw [reverse_reading,c,Complex.conj_ofReal]

#print axioms reverse_reading
#print axioms aligned_eq

end IntegerLevel
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
