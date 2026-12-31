import ParityReleaseBand
import ParityRegulatorMatch
/-!
# The mesh and separation limits leave only unrestricted expectations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}

open Aligned
variable {ht : 0 < τ} {hg : 0 < g} {ε : ℝ}

def releaseValues (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (g : ℝ) (ht : 0 < τ) (v : ℕ+) (P : Controls) (b u w : ℕ) : Set (ℝ × ℝ) :=
  {x | ∃ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings),
    t.SharedReadings q ∧ x = (A.releasedBalance t ht q,A.releasedBand t ht q b)}

theorem combined_zero (r : Rule S.setup) (P : Controls) (g L : ℝ) :
    Tendsto (fun m => phasePrice S r P g (distance L (fraction m)) +
      cutoffPrice r g L (distance L (fraction m))) atTop (𝓝 0) := by
  have a := ((sep_limit L).pow 2).const_mul (Linked.releasePrice r (L*g/4) * (g/4)^3)
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,cutoffPrice] using
    (phase_zero (P:=P) S r g L).add a

def targetError (hL : 0 < L) (m : ℕ+) (hg : 0 < g) (j : ℕ) :=
  continuumOdd hL m hg - model m g j

theorem target_limit (hL : 0 < L) (m : ℕ+) (hg : 0 < g) :
    Tendsto (fun j => targetError hL m hg j - interactingError m j g hL) atTop (𝓝 0) := by
  have w : Tendsto (fun j => scaled m j g hL) atTop (𝓝 (continuumOdd hL m hg)) :=
    scaled_limit m hg hL
  have e := (tendsto_const_nhds (x:=continuumOdd hL m hg) |>.sub w).add (regulator_limit m g)
  rw [sub_self,zero_add] at e
  apply e.congr
  intro j
  unfold targetError interactingError regulatorError
  ring

theorem fullFamily.release_accuracy (f : fullFamily S r hL g v P) (hl : 2 < l.val)
    (ht : 0 < τ) (hg : 0 < g) (large : Release.threshold S.setup (3*(L*g/4)^3) ≤ stop L g v)
    (b : ℕ) (he : 0 < ε) :
    ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      (releaseValues S r hL g ht v P b u w).Nonempty ∧
      ∀ x ∈ releaseValues S r hL g ht v P b u w,
        |targetError hL (separationIndex v l u) hg (meshIndex l w) - x.1| < ε ∧
        |targetError hL (separationIndex v l u) hg (meshIndex l w) - x.2| <
          ε + Linked.outsideCost r * radius l b * (g/4) := by
  have z : Tendsto (fun u => running (L:=L) (separationIndex v l u) g) atTop (𝓝 0) := by
    simpa only [zero_mul,running,Function.comp_apply] using
      ((sep_limit L).comp (short_separation hl.le v)).mul_const (g/4)
  have d := (combined_zero r P g L).comp (short_separation hl.le v)
  filter_upwards [d.eventually (gt_mem_nhds (half_pos he)),
    z.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop b] with u price small hu
  have a := (target_limit hL (separationIndex v l u) hg).comp (fine_mesh hl.le)
  filter_upwards [Metric.tendsto_nhds.mp a _ (half_pos he),eventually_ge_atTop b,
    eventually_gt_atTop (0:ℕ)] with w grid hw pos
  obtain ⟨A⟩ := f.aligned (u:=u) (w:=w) (by omega)
  obtain ⟨t⟩ := A.path_exists
  obtain ⟨q,a⟩ := t.shared_readings
  refine ⟨⟨_,A,t,q,a,rfl⟩,?_⟩
  rintro x ⟨D,t',q',a',rfl⟩
  rw [Real.dist_eq,sub_zero] at grid
  constructor
  · have k := D.released_balance t' ht q' hg large small a'
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add grid (k.trans_lt price)).trans_eq
      (add_halves ε))
  have k := D.release_band t' ht q' hg large small a' hl hu hw
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add grid
    (k.trans_lt (add_lt_add_left price _))).trans_eq (by ring))

#print axioms combined_zero
#print axioms target_limit
#print axioms fullFamily.release_accuracy
end YMCS.Torus.ParityClover.Grid
end
