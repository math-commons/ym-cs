import LoopTimeBathSheet
/-!
# The exact swap estimate on matched cubes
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

variable (w : Mesh 1) (p : 0 < n) (C : ℕ → Spatial (cube w n)) (v : Tape ℤ)

lemma fit_window (p : 0 < n) (f : fit (cut w (3*n)) v) :
    LinkedWindow (cube w n) v (step w) (2*n) := by
  have a : 0 ≤ step w := by unfold step; positivity
  have b := width w p
  refine ⟨a,fun x g => ?_⟩
  rw [period_count]
  obtain ⟨h,k⟩ := f x g
  push_cast at b ⊢
  simp only [add_mul,mul_assoc]
  omega

theorem measured (l : ℕ) (p : 0 < n) (f : fit (cut w (3*n)) v) :
    secondDifference (linked (beta 1 w.a) l C v (step w)) (2*n) ≤ bill l n w := by
  have s : EvenBox (short w n) := sheet_even w (by unfold large;omega) (by omega)
  have y := thermal_swap (held w) l (cut w (3*n+3*n)) (cut_size w p) s C v f
    (step w) n (width w p) ((width_next w n).trans (congrArg (· + step w) (width w p).symm))
  rw [bill,fee,Padding.toll,Padding.toll,
    show 3*n+3*n-3*n = 3*n by omega,
    show large n-(3*n+3) = 3*n+3*n by unfold large;omega]
  exact y

end Bath

#print axioms Bath.fit_window
#print axioms Bath.measured

end YMCS.Torus.WilsonLoop.Time
