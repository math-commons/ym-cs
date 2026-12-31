import ParityTailChoice
import ParityScalarWindow
/-!
# One cube, history family and covariance estimate for every comparison tolerance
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
variable {n : ℕ}

theorem fixed_cube_transport (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      (∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧ CurlBounds S ht g A c C) ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, ∀ᶠ n in atTop,
          ∃ (γ D K : ℝ) (p : ℕ) (δ : ℝ), 0 < δ ∧
            pricedWilson S r hL hg ht v P b n ε γ D K p δ := by
  obtain ⟨l,S,r,o,hl,curls,d⟩ := full_spatial_histories ht hg
  refine ⟨l,S,r,o,hl,curls,?_⟩
  filter_upwards [d] with L a hL
  filter_upwards [a hL,(stop_limit hg hL).eventually
    (eventually_ge_atTop (Release.threshold S.setup (3*(L*g/4)^3))),
    (stop_limit hg hL).eventually (eventually_ge_atTop (2 * radialCost S.setup))]
    with v f large wide
  obtain ⟨P,f⟩ := f
  refine ⟨P,f,fun ε he => ?_⟩
  let η := ε/3/2/2/2/2
  have e : 0 < η := by unfold η; positivity
  have t := ((radius_zero (l:=l) (by omega)).const_mul (Linked.outsideCost r)).mul_const (g/4)
  rw [mul_zero,zero_mul] at t
  filter_upwards [t.eventually (ge_mem_nhds (half_pos e))] with b tail
  have y : releaseAccurate S r hL hg ht v P b η := by
    unfold releaseAccurate
    filter_upwards [f.release_accuracy (by omega) ht hg large b (half_pos e)] with u cu
    filter_upwards [cu] with w hw
    refine ⟨hw.1,fun x hx => ?_⟩
    have h := hw.2 x hx
    exact ⟨h.1.trans (half_lt_self e),
      h.2.trans_le ((add_le_add_right tail _).trans_eq (add_halves η))⟩
  have h : 3 ≤ l.val := by omega
  have q := reduce_pair h o (by positivity : 0 < ε/3/2/2/2) wide y
  have s := reduce_phase h o (by positivity : 0 < ε/3/2/2) wide q
  have z := reduce_singles h o (by positivity : 0 < ε/3/2) wide s
  have a := reduce_old_triple h o (by positivity : 0 < ε/3) wide z
  exact a.mono (fun _ w => w.compareByPrice h o he wide)

#print axioms fixed_cube_transport
end YMCS.Torus.ParityClover.Grid
end
