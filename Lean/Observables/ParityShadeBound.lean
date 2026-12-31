import ParityShadeLimit
/-!
# An absolute ultraviolet bound for the scaled odd continuum observable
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
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}


variable {S r hL}

theorem fullFamily.envelope (f : fullFamily S r hL g v P) (hl : 2 ≤ l.val)
    (hg : 0 < g) (u : ℕ) :
    |continuumOdd hL (separationIndex v l u) hg| ≤ allCost r*(g/4) +
      P.rough*(g/4)^3*(distance L (fraction (separationIndex v l u)))^2 := by
  have y := ((scaled_limit (separationIndex v l u) hg hL).comp (fine_mesh hl)).abs
  refine le_of_tendsto y ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with w pos
  obtain ⟨A⟩ := f.aligned (u:=u) (w:=w) (by omega)
  exact scaled_envelope S r hL hg A.h A.exactPath

theorem fullFamily.eventual_bound (f : fullFamily S r hL g v P) (hl : 2 ≤ l.val)
    (hg : 0 < g) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ u : ℕ in atTop, |continuumOdd hL (separationIndex v l u) hg| < allCost r*(g/4) + ε := by
  have d := (sep_limit L).comp (short_separation hl v)
  have a := (d.pow 2).const_mul (P.rough*(g/4)^3)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds he)] with u q
  exact (f.envelope hl hg u).trans_lt (add_lt_add_right q _)

theorem finite_band (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), 32 ≤ l.val ∧
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧ ∀ ε : ℝ, 0 < ε →
          (∀ᶠ u : ℕ in atTop, |continuumOdd hL (separationIndex v l u) hg| < allCost r*(g/4) + ε) ∧
          ∀ᶠ b in atTop, approximates S r hL hg v P ε b := by
  obtain ⟨l,S,r,hl,t⟩ := full_histories ht hg
  refine ⟨l,S,r,hl,?_⟩
  filter_upwards [t] with L a hL
  filter_upwards [a hL] with v q
  obtain ⟨P,f⟩ := q
  exact ⟨P,f,fun ε e => ⟨f.eventual_bound (by omega) hg ε e,f.limit (by omega) hg ε e⟩⟩

#print axioms fullFamily.envelope
#print axioms finite_band
end YMCS.Torus.ParityClover.Grid
end
