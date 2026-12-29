import DepthFourthStep

/-! Uniqueness of the quartic jet. We only apply the rooted estimate to
a fixed limit tensor. Its Ward correction is identically zero. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}
open YMCS.Variation Mixed.Susceptibility
open Continuation

lemma apply_quadri (y : SmoothedStep l τ r Z) (hl : 2 ≤ l.val) (ht : 0 < τ)
    {G : Tensor (fine l y.s.M) 2} (g : Common l τ G)
    {U V : Tensor (fine l y.s.M) 3} (u : Accum l τ U) (v : Accum l τ V)
    (e : AngleSlot y.s.M) (w : ListOf y.s.M 3) :
    applyAt y.S (U-V) e w =
      (l.val:ℝ) * quadri (U-V) (y.raw e) (y.raw (w 0)) (y.raw (w 1)) (y.raw (w 2)) := by
  rw [← u.replace4 hl ht g v (y.raw_eq e) (y.raw_eq (w 0)) (y.raw_eq (w 1)) (y.raw_eq (w 2)),
    quadri_expand,applyAt]
  apply congrArg ((l.val:ℝ) * ·)
  refine sum_congr rfl fun i _ => ?_
  have h : unit i - unit i = Infinitesimal.gradient (0 : Site (fine l y.s.M) → Axis → ℝ) :=
    (sub_self _).trans (zero_gradient _)
  rw [← u.replace4 hl ht g v h (y.rooted_eq i (w 0)) (y.rooted_eq i (w 1)) (y.rooted_eq i (w 2)),quadri_entry]
  simp only [sheet,Fin.prod_univ_three]
  rfl

theorem quartic_contraction (hl : 2 ≤ l.val) (ht : 0 < τ)
    (hr : 0 < r) (hz : 0 ≤ Z) (hd : 0 ≤ D)
    (f : FaceTest l τ r D) (m : Smooth l τ r (Z/l.val))
    (cubic : UniqueJet l τ 2) (small : factor l 3 r Z D ≤ 1/2) : ExceptTop l τ 3 := by
  intro M T T' U U' a b t t' u u' K k w
  obtain ⟨G,g⟩ := cubic (fine l M)
  choose P S q using fun i => m (a i).old.live (a i).B
  apply transferred hr hz hd f (by decide : 3 ≤ 4) small a P S q _ k w
  refine tendsto_pi_nhds.mpr fun e => tendsto_pi_nhds.mpr fun v => ?_
  have lim := raw_limit (x := a) hl ht u.1
  have z := (quadri_limit (tendsto_const_nhds (x := U-U')) (lim e) (lim (v 0))
    (lim (v 1)) (lim (v 2))).const_mul (l.val:ℝ)
  rw [Pi.sub_apply,Pi.sub_apply,out_limit4 hl ht g t u e v,out_limit4 hl ht g t' u' e v,
    add_sub_add_right_eq_sub,← mul_sub,← quadri_sub]
  refine z.congr fun i => ?_
  let y : SmoothedStep l τ r Z := ⟨(a i).sel,P i,S i,q i⟩
  exact (apply_quadri y hl ht g (U := U) (V := U') ⟨_,u⟩ ⟨_,u'⟩ e v).symm

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge

namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData Continuation VacuumDensity.Mixed
open Susceptibility.SmoothedStep

/-- For every shape, all actual Wilson stages have the same limiting
fourth derivative tensor. No bound on the sequence of couplings is needed. -/
theorem quartic_limit {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val → RootGauge.UniqueJet l τ 3 := by
  obtain ⟨r,D,Z,hr,hd,hz,g⟩ := transport ht
  refine ⟨RootGauge.threshold r Z D,fun l o hl e => ?_⟩
  obtain ⟨f,m⟩ := g l o hl
  have u := RootGauge.consequence (by omega) ht hr hz hd.le f m e
  have k := u.1 (cubic_source ht hr hz l)
  have j := u.2.1 (quartic_source ht hr hz k)
  have c := RootGauge.unique_jet (by omega) ht k (RootGauge.cubic_contraction
    (by omega) ht hr hz hd.le f m (RootGauge.both_small e).1)
  exact RootGauge.unique_jet (by omega) ht j (RootGauge.quartic_contraction
    (by omega) ht hr hz hd.le f m c (RootGauge.both_small e).2)

end YMCS.Descent
