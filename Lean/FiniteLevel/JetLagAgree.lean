import JetLagLocal
/-!
# Independence of the choices of expansions outside the retained segment
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

open Torus.ParityClover Torus.ParityClover.Flow

variable (i : Fin (h.n+1)) {n : ℕ} (hn : n ≤ i.val)
variable (q : t.Readings) (c : t.Expansions)


variable {c c' : t.Expansions} {v v' : t.Views n} {q q' : t.Readings}
    (e : ∀ j ∈ segment (h.n+1) i.val n, c j = c' j)
include e

lemma same_last : t.lastBond i c n = t.lastBond i c' n := by
  unfold lastBond
  apply congrArg
  funext y
  refine sum_congr rfl fun k h => ?_
  unfold Trail.term
  rw [e k h]

lemma same_single (j : Fin 2) : t.shortSingle i c n j = t.shortSingle i c' n j := by
  unfold shortSingle
  apply congrArg
  funext y
  refine sum_congr rfl fun k h => ?_
  unfold Trail.moveMark
  rw [e k h]

theorem agree_at (eq : q i = q' i) (ev : v i hn = v' i hn) :
    t.limitedAt q c v i = t.limitedAt q' c' v' i := by
  rw [t.last_formula i hn q c v,t.last_formula i hn q' c' v',
    t.same_last i e,t.same_single i e 0,t.same_single i e 1,ev]
  let F (z : (t.tests i).Terms) :=
    applyMatrix z (Flow.sample (t.system i) ((t.system i).probeCore z.realMean.carry) t.amplitude)
      + higherPart z
  exact congrArg (· + _) (congrArg F eq)

#print axioms agree_at
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
