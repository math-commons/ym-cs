import LoopTimeSwapPort
/-!
# Mixed signed swap and the finite second time difference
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

open Corridor
variable {i : Index} {f : Obs i}

def window (l : ℕ) (h : ℤ) (f : Obs i) (j : ℕ) : ℝ := (site l i f (tr (1+j*h) f)).re

lemma moved (l : ℕ) (c : Continuous f) (x y : ℤ) :
    (XJ.innerRP (beta 1 i.2.a) l (tr y f) (tr x f)).re =
      (site l i f (tr (1+x+y) f)).re := by
  change (finite l i (tr x f) (tr y f)).re = _
  rw [← Chains.site_link _ (tr_cont _ c) (tr_cont _ c),tr_tr,Chains.site_shift _ _ _ c c]
  rw [show x+(1+y)=1+x+y by ring]

lemma expansion (l : ℕ) (c : Continuous f) (x y : ℤ) :
    let F := fun U => tr x f U - tr y f U
    (XJ.innerRP (beta 1 i.2.a) l F F).re =
      (site l i f (tr (1+x+x) f)).re - (site l i f (tr (1+x+y) f)).re -
        ((site l i f (tr (1+y+x) f)).re - (site l i f (tr (1+y+y) f)).re) := by
  dsimp only
  have a := tr_cont x c
  have b := tr_cont y c
  have t : Continuous (fun U => tr x f U - tr y f U) := a.sub b
  rw [XJ.inner_sub_right _ _ a b t,XJ.inner_sub_left _ _ a b a,
    XJ.inner_sub_left _ _ a b b]
  simp only [Complex.sub_re,moved _ c]

lemma jump (l : ℕ) (c : Continuous f) (p q h : ℤ) (j : ℕ) (a : p=j*h) (b : q=p+h) :
    let F := fun U => tr p f U - tr q f U
    (XJ.innerRP (beta 1 i.2.a) l F F).re = secondDifference (window l h f) (2*j) := by
  dsimp only
  rw [expansion _ c]
  simp only [secondDifference,window,a,b]
  push_cast
  ring_nf

end Swap
end Mixed

#print axioms Mixed.Swap.moved
#print axioms Mixed.Swap.expansion
#print axioms Mixed.Swap.jump

end YMCS.Torus.WilsonLoop.Time
