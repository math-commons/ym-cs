import WindowMotion
import LoopTimeCorridorClock
import LoopTimeMixedSite
/-! Actual site-reflected correlations of shifted finite-width observables. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked

variable {N : Shape} {β : ℝ} {l r n : ℕ} {R h : ℤ} {ι : Type}
    {K : ℤ → ι → ι → ℂ}

open Mixed

def moveField (d : ℤ) (F : Field N → ℂ) := fun U => F (shiftBy d U)

lemma moves (a b : ℤ) (F : Field N → ℂ) :
    moveField a (moveField b F) = moveField (a+b) F := by
  funext U
  simp only [moveField,Corridor.shift_sum,Int.cast_add]

def panel (β : ℝ) (l : ℕ) (F : ι → Field N → ℂ) (t : ℤ) (i j : ι) :=
  XJ.innerRP β l (moveField (t-1) (F i)) (F j)

lemma transport {F : ι → Field N → ℂ} (i j : ι) (x y : ℤ) (a : Continuous (F j))
    (b : Continuous (moveField x (F i))) :
    panel β l F (x+y+1) i j =
      XJ.innerRP β l (moveField x (F i)) (moveField y (F j)) := by
  have v : XJ.innerRP β l (moveField x (F i)) (moveField y (F j)) =
      XJ.innerRP β l (moveField y (moveField x (F i))) (F j) :=
    plane_symmetry _ _ a b _
  rw [v,moves,panel,show x+y+1-1=y+x by omega]

lemma read_site (e : (N 2).val = endIndex n+1)
    {F : ι → Field N → ℂ} (i j : ι) (x y : ℤ) (a : Continuous (F j))
    (b : Continuous (moveField x (F i))) :
    panel β l F (x+y+0) i j =
      expectation β l (fun U => conj (moveField y (F j) ((origin e).mirror U)) *
         moveField x (F i) U) := by
  rw [show x+y+0=x+(-1+y)+1 by omega,transport i j x (-1+y) a b,← moves]
  refine congrArg (expectation β l) (funext fun U => ?_)
  rw [mirror_link,mul_comm]
  simp only [moveField,Int.cast_neg,Int.cast_one]

theorem supported (e : (N 2).val = endIndex n+1)
    {u : XJ.Cut N r} {F : ι → Field N → ℂ} (v : ∀ i, Continuous (F i))
    (w : ∀ i x, |x| ≤ R → XJ.Early u (moveField x (F i))) :
    Supported β l e u R (fun i x => moveField x (F i)) (panel β l F) where
  cont i x q := (w i x q).1
  near i x q := early_near e u (w i x q)
  patch i x q := (w i x q).2
  site i j x y q _ := read_site e i j x y (v j) (w i x q).1
  link i j x y q _ := transport i j x y (v j) (w i x q).1

#print axioms transport
#print axioms read_site
#print axioms supported

end YMCS.Torus.WilsonLoop.Time.Separation

