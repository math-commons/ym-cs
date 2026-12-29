import LoopTimeSwapJump
/-!
# An inequality for arbitrary mixed signed strips before choosing a schedule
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

variable (D : ℕ → Spatial (rect a b t t)) (w : Tape ℤ)
variable (z : Mesh 1) (l : ℕ) (P : Plan m)
variable {A : Fin m → Site (rect a b r r)} {B : Fin m → Site (rect a b t t)}

def jumpRead (p q : ℤ) (f : Field N → ℂ) : Field N → ℂ := fun U => slide p f U - slide q f U

theorem cost (i : ℕ) (e : t = s+1+(r+1+n)) (q : fit r w) (p : ∀ j, Together (A j) (B j))
    (g : ∀ j, LinkRP.margin r 2 (A j)) :
    let f := jumpRead (s+1:ℕ) (n+1:ℕ) (mixed D w z l P B)
    let u := mixed (resize r ∘ D) w z l P A
    (XJ.innerRP (beta 1 z.a) l f f).re ≤
      4 * Padding.factor (beta 1 z.a) l a b r s i * Padding.factor (beta 1 z.a) l a b n i t *
        |LengthChange.price (beta 1 z.a) l a b s n| * |(XJ.innerRP (beta 1 z.a) l u u).re| := by
  let F := jumpRead (s+1:ℕ) (n+1:ℕ) (mixed D w z l P B)
  have y (U : Field (rect a b t t)) :
      Padding.swapRead (N:=rect a b t t) e (panel D w z l P A)
        (Plane.early (LengthChange.count a b t t) U) = F U :=
    congrArg₂ (· - ·) (long_panel D w z l P e q p g U)
      (long_panel D w z l P (n:=s) (s:=n) (by omega) q p g U)
  have x := Padding.square_identify (beta 1 z.a) l (LengthChange.count a b t t) _ F y
  have h := Padding.square_identify (beta 1 z.a) l (LengthChange.count a b r r)
    (panel D w z l P A) _ (short_panel D w z l P q g)
  have d := Padding.square_swap (InfiniteBox.held z) l a b i e (panel D w z l P A) (panel_cont D w z l P)
  refine x.ge.trans (d.trans_eq ?_)
  rw [h]

end Swap
end Mixed

#print axioms Mixed.Swap.cost

end YMCS.Torus.WilsonLoop.Time
