import SignalFixed
import SignalAcross
/-!
# A single finite level, geometric separations and two independent dilations
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Signal

open Filter YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.Depth Real
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open scoped Topology

variable {r l j : ℕ} {B : Schedule} {c : Free.Span}
  {α : Type} {U : Filter α} {D : α → ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Marked.XJ.Match.Compatible
variable {m : ℕ+} {z d K : ℝ} {S : LadderScheme m 1 (l:ℤ)}

def distance (c : Free.Span) (m : ℕ+) (p : ℕ) := (c.size/8) / (m.val:ℝ)^p

def Checks (S : LadderScheme m 1 (l:ℤ)) (d K : ℝ) (c : Free.Span) :=
  let D := distance c m
  let z := c.size/4
  CloverReadings S z (d*z) K (fun x => (D x:ℂ)^6 * two l c (D x))
    (fun x => (D x:ℂ)^48 * sixteen l c (D x))

theorem Thermal.level (u : Thermal B l (2*l)) (hl : 0 < l)
    (hm : 2 ≤ m.val)
    (pp : PureLadders S.setup S.rate S.bound S.volume S.slope S.rate₀)
    (hd : 0 < d) (le : d ≤ reduced m S.rate₀/8) (g : 2 ≤ K)
    (size : c.size/4 < sizeLimit S.volume S.slope d) (test : Checks S d K c) :
    GapAt l (2*l) := by
  have pos := c.pos
  have z : 0 < c.size/4 := by positivity
  have w := PureLadders.stops (S:=S) pp z size
  have y := (volume_rate z size).2.2.trans le
  have many := CloverReadings.tests test w z y hm zero_lt_one (mul_pos hd z) g
  have e : (1:ℝ) < m.val := by exact_mod_cast (show 1 < m.val by omega)
  have a : Tendsto (distance c m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt e)
  exact u.gap (by omega) many a (Eventually.of_forall (fun _ => by unfold distance; positivity))

#print axioms Thermal.level

end YMCS.Signal
