import SerialRead
/-!
# A physical step for every compatible incoming chart and any aligned link
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open Chosen Charts
variable {P : Plan l 1} {k i n d m : ℕ} {δ t J ρ s p w q : ℝ} {ht : 0 < t}
    {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {I : Laws M}
    {X : ℕ → Record}

namespace Serial
variable {α : ℝ} {g : 0 < α} {B : Book} {x : Record}

open Slice.Continuation
def Infrastructure (l : ℕ+) (g : 0 < α) :=
  ∃ t, 0 < t ∧ t ≤ 1/2 ∧ Solvers l 1 g.le t

def fluct (x : Record) := (√x.coupling)⁻¹

def Transit (P : Plan l 1) (g : 0 < α) (B B' : Book) (cap : ℝ) :=
  ∀ k : ℕ, 1 ≤ k → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {a h s δ p w r : ℝ} {d i : ℕ} (b : Link P a h s δ p w r d i),
      0 < h → 0 < d → δ ≤ cap → fluct b.output ≤ ε₀ → fluct b.output ≤ δ →
      At P g B h k i b.input → At P g B' h k (i+1) b.output

theorem transit (hl : 2 ≤ l.val) (f : Infrastructure l g) (P : Plan l 1) (B : Book) :
    ∃ B' cap, 0 < cap ∧ Transit P g B B' cap := by
  have ht : (0:ℝ) < 1 := one_pos
  obtain ⟨t,pt,a,sol⟩ := f
  obtain ⟨m,H,hm,hh,z⟩ := vacuum_range l ht
  obtain ⟨L,avail,_,ad⟩ := second_supply hl ht g pt a sol hm B.pure
  obtain ⟨R⟩ := allow g pt hm hh ad
  obtain ⟨S,d₀,b₀,N⟩ := make_room hm hh R B.log
  obtain ⟨c,pc,chart⟩ := from_link (lt_min P.core.width B.pure.analytic)
  obtain ⟨u,pu,small⟩ := proxy_size hl ht P.core.rate P.core.cost P.core.width P.core.pos pc
  obtain ⟨y,py,inside⟩ := to_link (lt_min (half_pos P.core.pos) (lt_min L.next.real pu))
  obtain ⟨d,T,dy⟩ := N.shorten pt py
  obtain ⟨cap,hcap,prepared⟩ := TwoFields.Coarse.mixed_prepare S (totalFee 1 L.bound)
  refine ⟨⟨L.next,T.next pt,framePrice R B.frame,framePrice_nn _ B.nn⟩,cap,hcap,fun k hk => ?_⟩
  obtain ⟨ε₀,pos,tune⟩ := prepared (B.log.times k).K
  refine ⟨ε₀,pos,?_⟩
  intro a₁ h s δ p w r d₁ i b ph hd top low clip prev
  obtain ⟨C,A,Y,old,germ,reg,same,log⟩ := prev
  have e := germ b.prev
  obtain ⟨E,carry⟩ := avail old (rebase b.B e)
  obtain ⟨j⟩ := realize_step (g := g) R old.old ht pt a hm z carry
  have hb := (div_pos_iff_of_pos_right (by positivity : 0 < (l.val:ℝ))).mp b.pos
  obtain ⟨step,heat₀⟩ := FirstChart.units b.pos
  have hs : 0 ≤ heat 1 (√(b.β/l.val))⁻¹ := heat₀.symm ▸ b.pos.le
  have window := AtCore.recut b.core j.choice pt (mul_pos (width_pos L pt) T.fits.1)
    dy inside P.core.pos (fun V hV => same_neighborhood old (P.core.disk b.prev)
      P.core.width e pc (fun h => ⟨(chart h).1,(chart h).2.1⟩)
      (small (Route.ends P.hr P.hw b.prev).1 (P.core.disk b.prev) b.core V hV)) b.window
  obtain ⟨U,good,ue,ud,_,light⟩ := tune (inv_pos.mpr (sqrt_pos.mpr b.pos)) low clip top
  have win : ExactDisk E b.W (halfWidth L * d) U.t U.δ := by
    rw [ue,ud]
    exact window
  rw [← ue] at step hs
  have out := advance_joint j pt a (T.times k) U hb hm hh hl step good light reg
    win hs B.nn log
  simp only [ue,heat₀] at out
  refine ⟨_,E.output,Y.out b.W.cut b.pos.le,carry.2.2,?_,reg.step _ _,
    same.step ph hd b.back b.pos.le,out.restrict (T.affine pt hk) le_rfl⟩
  intro C' A' G' post
  exact (fresh_output old.old E b.B e).trans (push_germ b.prev b.B post rfl).symm

#print axioms transit

end Serial

end YMCS.Level.PureGuard
