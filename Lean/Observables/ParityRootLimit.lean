import ParityRootBand
import ParitySignHistory
/-!
# The mixed terms suffice at any fixed tolerance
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

open Aligned Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
variable {ht : 0 < τ} {hg : 0 < g} {ε : ℝ}

def mixedValues (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (g : ℝ) (ht : 0 < τ) (v : ℕ+) (P : Controls) (b u w : ℕ) : Set ℝ :=
  {x | ∃ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings),
    t.SharedReadings q ∧ x = A.mixedBand t ht q b}

def mixedAccurate (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (hg : 0 < g) (ht : 0 < τ) (v : ℕ+) (P : Controls) (b : ℕ) (ε : ℝ) :=
  ∀ᶠ u in atTop, ∀ᶠ w in atTop,
    (mixedValues S r hL g ht v P b u w).Nonempty ∧
    ∀ x ∈ mixedValues S r hL g ht v P b u w,
      |targetError hL (separationIndex v l u) hg (meshIndex l w) - x| < ε

theorem reduce_phase (hl : 3 ≤ l.val) (o : Odd l.val) (he : 0 < ε)
    (wide : 2 * radialCost S.setup ≤ stop L g v)
    (f : reducedAccurate S r hL hg ht v P b (ε/2)) :
    mixedAccurate S r hL hg ht v P b ε := by
  obtain ⟨K,k,h⟩ := uniform_lift ht
  obtain ⟨d,kd⟩ := pow_unbounded_of_one_lt (2*K^2) (by norm_num : (1:ℝ) < 2)
  obtain ⟨γ,D,s⟩ := Carry.Phase.spatial_exists S.setup ht
  have c := ((sep_limit L).comp (short_separation (by omega : 2 ≤ l.val) v)).const_mul
    (phaseBandPrice r d γ D g b)
  rw [mul_zero] at c
  filter_upwards [f,c.eventually (gt_mem_nhds (half_pos he)),
    eventually_ge_atTop b] with u m e hu
  filter_upwards [m,eventually_ge_atTop b] with w hw g₀
  obtain ⟨⟨_,A,t,q,bq,_⟩,test⟩ := hw
  refine ⟨⟨_,A,t,q,bq,rfl⟩,?_⟩
  rintro _ ⟨A,t,q,bq,rfl⟩
  have y := test _ ⟨A,t,q,bq,rfl⟩
  have z := A.phase_band t ht q wide k (h l o hl) kd.le s hg hu g₀
  exact (abs_sub_le _ (A.reducedBand t ht q b) _).trans_lt
    ((add_lt_add y (z.trans_lt e)).trans_eq (add_halves ε))

#print axioms reduce_phase
end YMCS.Torus.ParityClover.Grid
end
