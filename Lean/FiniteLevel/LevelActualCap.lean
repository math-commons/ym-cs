import LevelProjectedFamily
import EvenBareNorm
/-!
# Initial variation and the uncut and restricted masses at the actual operator norm threshold
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}


variable {g : Grid A δ k l.val} {σ a : ℝ}

def dome (N : Shape) (a : ℝ) := {U : Field N | LocalDet.Cap a U}

theorem Ready.cap (h : Ready g (a^2/4) σ) (v : 0 < a) (hs : faces s ≤ 648) (j : ℕ) :
    Captured (betaAt g.scheme j) k (4*(σ*betaAt g.scheme j))
      (dome (site g.scheme s j) a) :=
  h.2.2.2.2 s hs j _ (measurable_cap v.le) (norm_cap v.le).subset

theorem Ready.push (h : Ready g (a^2/4) σ) (v : 0 < a)
    (s : Shape3) (b : Boxes s) (j n : ℕ) :
    let N := site g.scheme s (n+j)
    let β := betaAt g.scheme (n+j)
    ∃ Q, Channel l n (betaAt g.scheme j) (site g.scheme s j) N Q ∧
      ‖asDensity (exactLaw l g.scheme s k j n) -
        asDensity (Q (clipped k β (measurable_cap (N:=N) v.le)))‖ ≤
      exp (-(4*(σ*β))) * mass β k (dome N a) :=
  h.observed s (face_boxes b) j n (measurable_cap v.le) (norm_cap v.le).subset

#print axioms Ready.cap
#print axioms Ready.push

end YMCS.Level
