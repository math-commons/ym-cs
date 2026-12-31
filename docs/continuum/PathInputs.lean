import WickClosure
/-!
# Inputs from the signed comparison, with the remainder expanded

The first theorem displays both estimates for a common block, scheme and rule.
It has no Gaussian trace formula or asymptotic limit among its hypotheses.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical Matrix
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
open YMCS.Curvature.Block.Matching Cluster
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.CloverTail
open YMCS.CloverTail.Wick (finished)
open YMCS.CloverTail.Gaussian (tri tree trilinear)
open YMCS.AnalyticHistory.Powers (Face)

variable {l : ℕ+} {τ : ℝ} {g L : ℝ}
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b n k : ℕ}


open YMCS.AnalyticHistory.Powers (feet)
def spatialInput (S : LadderScheme l τ 1) (ht : 0 < τ) (g A c C : ℝ) :=
  ∀ {r : Rule S.setup} {L : ℝ} {hL : 0 < L} {v : ℕ+} {P : Controls} {u w : ℕ}
    (B : Aligned S r hL g v P u w) (t : B.Path) (T : t.Cores)
    (x y : Face (t.edge 0).first.grid),
    (∀ j, |t.highCov j (T j) x y| ≤ A / ((l.val:ℝ)^j.val)^3 *
      Real.exp (-c * (Torus.WilsonLoop.Marked.Ball.Slot.PairSum.gap (feet x) (feet y)
        / (l.val:ℝ)^j.val))) ∧
    |t.endCov ht T x y| ≤ Transport.stopCost (fun _ => topCount v) τ C /
      ((l.val:ℝ)^(u+w))^3

theorem signed_inputs (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      (∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧ spatialInput S ht g A c C) ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      ∀ᶠ u in atTop, ∀ᶠ w in atTop,
        (∃ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings), t.SharedReadings q) ∧
        ∀ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings), t.SharedReadings q →
          let m := separationIndex v l u
          let I := middle A.h.n w b
          |distance L (fraction m)^5 * (mixed hg (geom m hL) 1).im - model m g (meshIndex l w) +
             ((∑ j ∈ I, A.memoryValue t ht q j n) +
              ((∑ j ∈ Iᶜ, A.physicalFree t ht q j) + A.terminalCoeff t ht q) +
              ∑ j ∈ I, A.extraValue t ht q j k n)| < ε := by
  obtain ⟨l,S,r,e,s,c,f⟩ := fixed_cube_gaussian ht hg
  refine ⟨l,S,r,e,s,c,?_⟩
  filter_upwards [f] with L a hL
  filter_upwards [a hL] with v h
  obtain ⟨P,_,k⟩ := h
  refine ⟨P,fun ε he => ?_⟩
  filter_upwards [k ε he] with b d
  filter_upwards [d] with n z
  filter_upwards [z] with k y
  filter_upwards [y] with u a
  filter_upwards [a] with w j
  obtain ⟨_,A,t,q,shared,_⟩ := j.1
  exact ⟨⟨A,t,q,shared⟩,fun B p s d => j.2 _ ⟨B,p,s,d,rfl⟩⟩

#print axioms signed_inputs

namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path) (ht : 0 < τ) (q : t.Readings)


theorem conversion (hg : 0 < g) :
    A.physicalScale t / (t.frame 0).scale^3 = factor g l w := by
  let m := separationIndex v l u
  let j := meshIndex l w
  have a := (grid m j hL).pos
  have d := (geom m hL).distance_pos
  change ((t.frame 0).scale * (gap j:ℝ)^3)^2 / distance L (fraction m) /
    (t.frame 0).scale^3 = g * (gap j:ℝ)^5 / 4
  rw [A.scale_eq t, ← mesh_distance m j hL]
  change (4 / ((grid m j hL).a * g) * (distance L (fraction m) / (grid m j hL).a)^3)^2 /
    distance L (fraction m) / (4 / ((grid m j hL).a * g))^3 =
      g * (distance L (fraction m) / (grid m j hL).a)^5 / 4
  field_simp

#print axioms conversion
end Aligned
end YMCS.Torus.ParityClover.Grid
end
