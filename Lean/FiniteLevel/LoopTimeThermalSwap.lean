import LoopTimeLinkedWindow
/-!
# A contour-independent thermal bound on the endpoint second difference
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

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {a b c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

theorem thermal_swap {β : ℝ} (v : 0 ≤ β) (l m : ℕ)
    (e : t = s+1+(r+1+n)) (p : EvenBox (rect a b r r))
    (C : ℕ → Spatial (rect a b t t)) (w : Tape ℤ) (u : fit r w)
    (h : ℤ) (j : ℕ) (k : (↑(s+1:ℕ):ℤ)=j*h) (q : (↑(n+1:ℕ):ℤ)=(↑(s+1:ℕ):ℤ)+h) :
    secondDifference (linked β l C w h) (2*j) ≤
      4 * Padding.factor β l a b r s m * Padding.factor β l a b n m t *
        |LengthChange.price β l a b s n| := by
  let F := fun U => read C (move (s+1:ℕ) w) U - read C (move (n+1:ℕ) w) U
  have y (U : Field (rect a b t t)) :
      Padding.swapRead (N:=rect a b t t) e (strip r C w)
        (Plane.early (LengthChange.count a b t t) U) = F U :=
    congrArg₂ (· - ·) (strip_shift C e w u U)
      (strip_shift C (n:=s) (s:=n) (by omega) w u U)
  have x := Padding.square_identify β l (LengthChange.count a b t t) _ F y
  have d := Padding.square_swap v l a b m e _ (strip_cont C r w)
  have z := linked_jump β l C w _ _ h j k q
  change (XJ.innerRP β l F F).re = _ at z
  rw [← z,← x]
  refine d.trans (mul_le_of_le_one_right ?_ (port_bound C p β l w))
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (Padding.factor_pos v _ _ _ _ _ _).le)
    (Padding.factor_pos v _ _ _ _ _ _).le) (abs_nonneg _)

end Bath

#print axioms Bath.thermal_swap

end YMCS.Torus.WilsonLoop.Time
