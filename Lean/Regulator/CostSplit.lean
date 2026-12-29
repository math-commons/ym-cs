import TrialCost

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

variable (ht : 0 < τ)


namespace TrialCost
variable (T : TrialCost l M)

theorem coarse (v : T.Limit B C b) (hu : Box u) :
    SeriesGradient.total T.parts.pack.low u = (leading B C b T.η u 0:ℂ) := by
  apply Jet.read_leading (along T.value (coarseAxis l M)) u hu (d := 2)
  refine (v u 0 hu (by intro i; simp)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((line_tends u).eventually boxes)] with t w
  rw [coarse_read T.value _ w,← argument_scale,smul_zero]

theorem displacement (v : T.Limit B C b) (hx : Box x) :
    SeriesGradient.total T.parts.pack.quad x = (leading B C b T.η 0 x:ℂ) := by
  apply Jet.read_leading (along T.value (freeAxis l M)) x hx (d := 2)
  refine (v 0 x (by intro i; simp) hx).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((line_tends x).eventually boxes)] with t w
  rw [free_read T.value _ w,← argument_scale,smul_zero]

include old ht in
theorem separate (v : T.Limit B C b) (hu : Box u) (hx : Box x) :
    lowAt T.parts.pack u x = lowAt T.whole.pack u x := by
  rw [whole_eval _ _ _ hu hx,Jet.read_head _ _ (box_arg u x hu hx) (v u x hu hx),
    leading_split B u x old ht,Complex.ofReal_add,← coarse B u T v hu,
    ← displacement B x T v hx]
  exact congrArg (fun z => SeriesGradient.total T.parts.pack.low u + z +
    SeriesGradient.total T.parts.pack.rest (argument u x))
    (quad_sum T.parts.pack x (fun _ => Jet.pure _ _))

include old ht in
theorem physical (v : T.Limit B C b) (f : Physical B T.whole.pack T.linear b T.η J) :
    Physical B T.parts.pack T.linear b T.η J := by
  obtain ⟨w,t,d⟩ := f
  refine ⟨w,t,?_⟩
  filter_upwards [d,(continuous_fst.tendsto _).eventually boxes,
    (continuous_snd.tendsto _).eventually boxes] with z g hu hx
  exact ⟨g.1,g.2.1,(separate B _ _ old ht T v hu hx).trans g.2.2⟩

include old ht s e in
theorem test (p : 0 < T.η) (f : T.Prices D h R D₀ δ) (k : R*ρ ≤ δ/2)
    (j : JetOf b β A J) (g : Physical B T.whole.pack T.linear b T.η J)
    (v : Describes (ρ*b) β A G) : Tested B h D R D₀ δ b := by
  have a := identify B h G old s e T f k j g v
  exact ⟨T.parts,J,p,j,physical B old ht T a g,check_price h T f⟩

end TrialCost
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
