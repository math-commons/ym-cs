import GramComparison
/-!
# The frame variation is charged once per site independently of the level
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)


open MeasureTheory
open ScoreRows.Propagation.Assembly.Moving
open YMCS.Vertices Comparison
open Forest (LawIndex component)
variable {w : Ledger} {S : Scale l m H} (R : Room P w S d δ)
  (T : Parameters)
  {G : Dens (fine l M)}
  (hp : pays w.rate.le w.K G)
  (root : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (tr : ReadsRoots E (halfWidth s*d) (m/2) (H+m/2) (j.matrix d) V)
  (hb : 0 < β) (hm : 0 < m) (hh : 0 < H) (hl : 2 ≤ l.val)
  (step : β*T.t^2 = (l.val:ℝ))
  (tu : TwoFields.Coarse.Ready S (totalFee 1 s.bound) T)
  (light : Mixed.light T * w.K ≤ 1)
  {D₀ : Window l M} {I : Laws (fine l M)} {c : ℂ}
  (i : LawIndex) (reg : I.Regular) (e : income A (component I i) w.ρ c G)
  (domain : ExactDisk E D₀ (halfWidth s*d) T.t T.δ)
  (heat₀ : 0 ≤ heat τ T.t)


variable {L : Dens (fine l M)} {b b₀ : ℝ}

namespace Realization
include j p a R root hl

lemma center_paid (paid : pays w.rate.le w.K L) :
    pays S.disk.data.pos.le (transferFee l (min P.α w.r) w.K)
      (centerRows j V d (scaleHigh S) w.ρ L) := by
  have k := le_min P.ha.le w.rate.le
  have f := transfer_price _ w.nn (j.carried_bound (hn := k) p a R.fits root
    w.pos R.transfer hl paid (min_le_left _ _) (min_le_right _ _))
  exact fun i => (lower_price _ _ _ R.low _ _).trans (f i)

include tr hb hm hh step reg domain tu hp light
theorem real_step (sg : income A I.a w.ρ c G) (paid : pays w.rate.le w.K L)
    (ri : RealIncome A I w.ρ b₀ L) (hn : 0 ≤ b) (ag : LocalVariation w.ρ b L) :
    Modulus (R.next p) (framePrice P b) E.output (I.out D₀.cut heat₀) := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have big := j.family_bound p a R.fits root w.pos R.transfer S (P.root_positive hm hh)
    R.jac (hn := le_min P.ha.le w.rate.le) hl hp (min_le_left _ _) (min_le_right _ _) R.rate
  have b₁ := j.mixed_family p a R.fits root w.pos R.transfer S (P.root_positive hm hh)
    R.jac T (hn := le_min P.ha.le w.rate.le) hl hp (min_le_left _ _) (min_le_right _ _) R.rate light
  have spec := j.spectrum hb p a hm hh R.fits.1 R.fits.2.1
  have y : pays S.disk.data.pos.le (logAllowance l P.α P.L P.ratio)
      (rawLog (H+m/2) (j.matrix d)) := fun i =>
    (lower_price _ _ _ (R.low.trans (min_le_left _ _)) _ _).trans
      (raw_log_price spec P.lp.le P.ratio_pos.le i)
  obtain ⟨q₁,G₁,g₁,e₁⟩ := mixed_integral_series S T _ _ hl b₁ tu y
  have h₀ := common_positive T l M τ (add_pos hh (half_pos hm))
  let Y := centerRows j V d (scaleHigh S) w.ρ L
  refine ⟨Real.log (commonUnit l M τ (H+m/2) T) + b₀ + q₁.re,G₁+Y,?_,?_,?_⟩
  · have ch := j.center_paid p a R root hl paid
    intro i
    rw [Pi.add_apply]
    refine (addCost _ _ _).trans ((add_le_add (g₁ i) (ch i)).trans_eq ?_)
    simp only [Room.next]
    ring
  · exact (LocalVariation.paid g₁ _).sum (j.center_frames p a R.fits root
      w.pos R.transfer tr hn ag)
  intro v hv
  have cn := j.center_comparison v hv p a R.fits root w.pos R.transfer tr sg ri
  change ‖component (I.out D₀.cut heat₀) .signed (outputLink s d v)‖ =
    Real.exp (_ + (YMCS.SeriesGradient.total (G₁+Y) v).re - E.output (outputLink s d v))
  rw [j.mixed_factor v hv p a R T root tr hb hm hh step tu .signed reg sg domain heat₀ big,
    fixedPart,local_total _ _ _ hv,local_total G₁ Y v hv]
  exact scalar_join h₀ cn (e₁ v hv)
end Realization

include j p a R hb hm hh hl step reg domain tu light
theorem advance_joint (hn : 0 ≤ b) (v : JointLog w b A I) :
    JointLog (R.next p) (framePrice P b) E.output (I.out D₀.cut heat₀) := by
  refine ⟨mixed_three_income j p a R T hb hm hh hl step tu light reg domain heat₀ v.signed,?_⟩
  obtain ⟨V,_,y,z⟩ := j.roots hb p a hm hh R.fits.1 R.fits.2.1
  obtain ⟨c,G,hp,e⟩ := v.signed .signed
  obtain ⟨b₀,L,paid,ag,ri⟩ := v.real
  exact j.real_step p a R T hp y z hb hm hh hl step tu light reg domain heat₀ e paid ri hn ag

#print axioms Realization.real_step
#print axioms advance_joint
end
end YMCS.Torus.Vacuum.Slice.Continuation
