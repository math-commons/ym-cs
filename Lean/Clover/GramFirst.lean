import GramAdvance
/-!
# Uniform frame control on the first untrimmed output

The angle radius, decay rate, cost per level and physical cutoff cap
are simultaneous and independent of the level and of the box. Only the
upper bound on the fluctuation parameter is chosen after the level.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open ScoreRows ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open Comparison
noncomputable section
variable {l : ℕ+} {M : Shape} {q : ℝ}

def JointPush (l : ℕ+) (q cap : ℝ) (out : Ledger) (b : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ {M : Shape} {β ε δ : ℝ}, 0 < β → 0 < ε → ε ≤ ε₀ → ε ≤ δ → δ ≤ cap →
    β*ε^2 = l.val →
    ∀ {B U : Branch l M β 1 (fun V => β * Torus.energy V)}
      {Q : Field M → ℝ} {m H z D : ℝ} {W : Comparison.Window l M},
      AtCore B (fun V => β * Torus.energy V) Q U q m H z D →
      YMCS.Level.PureGuard.Physical U W (q/2) ε δ →
      ∀ h : 0 ≤ heat 1 ε, JointLog (out.times k) b Q ((Laws.start _ β k).out W.cut h)

theorem joint_push (hl : 2 ≤ l.val) (hq : 0 < q) :
    ∃ out : Ledger, ∃ cap b : ℝ, 0 < cap ∧ 0 ≤ b ∧ JointPush l q cap out b := by
  have ht : (0:ℝ) < 1 := one_pos
  obtain ⟨w,start⟩ := joint_origin
  obtain ⟨r,t,g,p,a,sol⟩ := setup l ht
  obtain ⟨m,H,hm,hh,n⟩ := vacuum_range l ht
  obtain ⟨w₀,init⟩ := initial l 1 g.le
  obtain ⟨s,avail,_,ad⟩ := second_supply hl ht g p a sol hm w₀
  obtain ⟨P⟩ := allow g p hm hh ad
  obtain ⟨S,d₀,b,R₀⟩ := make_room hm hh P w
  obtain ⟨y,py,inside⟩ := to_link (lt_min (half_pos hq) s.next.real)
  obtain ⟨d,R,dy⟩ := R₀.shorten p py
  obtain ⟨cap,hcap,prepared⟩ := TwoFields.Coarse.mixed_prepare S (totalFee 1 s.bound)
  refine ⟨R.next p,cap,framePrice P 0,hcap,framePrice_nn _ le_rfl,fun k hk => ?_⟩
  obtain ⟨ε₀,pos,tune⟩ := prepared (w.times k).K
  refine ⟨ε₀,pos,?_⟩
  intro M β ε δ hb hp low clip top step B U Q m₁ H₁ z D W core phys heat₀
  obtain ⟨T,good,rfl,rfl,_,light⟩ := tune hp low clip top
  have old := init (fine l M) β hb
  obtain ⟨E,c⟩ := avail old B
  obtain ⟨j⟩ := realize_step (g := g) P old.old ht p a hm n c
  obtain ⟨fit,agree⟩ := core.disk j.choice p (mul_pos (width_pos s p) R.fits.1) dy
    (fun h => small_mono (inside h) (min_le_left _ _))
    (fun h => small_mono (inside h) (min_le_right _ _)) hq phys
  have log := advance_joint j p a (R.times k) T hb hm hh hl step good light
    (Laws.start_regular _ _ _) fit heat₀ le_rfl (start k (fine l M) β)
  exact (log.restrict (R.affine p hk) le_rfl).on_disk agree

#print axioms joint_push
end
end YMCS.Torus.Vacuum.Slice.Continuation
