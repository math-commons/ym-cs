import LoopMarkedExactView
/-!
# Pullback of pure gauge inputs directly from a recorded move
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable

open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum.Slice.ScoreRows
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M N : Shape} {τ β t ξ Z μ₁ H₁ : ℝ} {k : ℤ}

open Germ
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {p : Setup l τ k}
    {i : ℕ} {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {G : Dens (fine l M)} {E : Branch l M β τ (candidate i p.t β A G)}
    {ε σ : ℝ} {J : Field (fine l M) → ℂ} {hσ : 0 ≤ σ}
    {W : Comparison.Window l M}
    (move : Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B E W)
    (channel : Channel p.s₂ B E J p.c ε p.ε ξ Z μ₁ H₁ hσ)
    (z : SingleChart p.t)
    {D : AnglesAt l M}
    (stage : Stage M (fine l M) p.t p.c D)

include move channel z in
lemma Channel.matches (U : Field M) (u : InPatch p U) :
    Equivalent (E.center U) (LocalLift.view p (through p channel.D) U) := by
  obtain ⟨stage,v⟩ := channel.installed move z
  rw [(stage.actual z u).2,v]
  obtain ⟨x,r,rfl⟩ := u
  rw [stationField,decode_low z p.pos x (r.trans stage.room)]
  exact ⟨_,rfl⟩

include move in
lemma preserves {U V : Field M} (u : InPatch p U) (v : InPatch p V)
    (g : Equivalent U V) : Equivalent (E.center U) (E.center V) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,core,_,cover,margin,_⟩ := move.data
  obtain ⟨y,a,rfl⟩ := u
  obtain ⟨w,b,rfl⟩ := v
  obtain ⟨f,r⟩ := g
  have h := cover.2.2 (b.trans_lt margin)
  rw [r] at h ⊢
  exact ⟨_,core.kinetic.matched.1 _ f (cover.2.2 (a.trans_lt margin)) h⟩

include move channel z in
theorem Channel.travels (h : Clear l τ Z μ₁ p.s₂.r p.t) :
    Travel p (through p channel.D) (parent l M) (chartFee Z/l.val) := by
  obtain ⟨stage,v⟩ := channel.installed move z
  refine ⟨fun U u => (stage.actual z u).1,stage.zero z,?_,
    through_cost z (h _ channel.built B _ _ channel.rep _ channel.follows)⟩
  intro U u w
  have one : InPatch p (1 : Field M) := ⟨0,by simpa using p.room.live.le,exp_zero p.t⟩
  have a := preserves move one u w
  rw [center_one] at a
  exact frame_join a (channel.matches move z U u)

#print axioms Channel.matches
#print axioms preserves
#print axioms Channel.travels
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
