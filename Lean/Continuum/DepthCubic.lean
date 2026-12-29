import DepthThirdStep
import UniformIteration

/-! Uniqueness of the cubic jet. We only apply the rooted estimate to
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

lemma zero_gradient (M : Shape) :
    (0 : Vars M) = Infinitesimal.gradient (0 : Site M → Axis → ℝ) := by
  ext i
  simp [Infinitesimal.gradient]

lemma apply_tri (y : SmoothedStep l τ r Z) (hl : 2 ≤ l.val) (ht : 0 < τ)
    {U V : Tensor (fine l y.s.M) 2} (u : Accum l τ U) (v : Accum l τ V)
    (e : AngleSlot y.s.M) (w : ListOf y.s.M 2) :
    applyAt y.S (U-V) e w =
      (l.val:ℝ) * tri (U-V) (y.raw e) (y.raw (w 0)) (y.raw (w 1)) := by
  rw [← u.replace3 hl ht v (y.raw_eq e) (y.raw_eq (w 0)) (y.raw_eq (w 1)),
    tri_expand,applyAt]
  apply congrArg ((l.val:ℝ) * ·)
  refine sum_congr rfl fun i _ => ?_
  have h : unit i - unit i = Infinitesimal.gradient (0 : Site (fine l y.s.M) → Axis → ℝ) :=
    (sub_self _).trans (zero_gradient _)
  rw [← u.replace3 hl ht v h (y.rooted_eq i (w 0)) (y.rooted_eq i (w 1)),tri_entry]
  simp only [sheet,Fin.prod_univ_two]
  rfl

theorem cubic_contraction (hl : 2 ≤ l.val) (ht : 0 < τ)
    (hr : 0 < r) (hz : 0 ≤ Z) (hd : 0 ≤ D)
    (f : FaceTest l τ r D) (m : Smooth l τ r (Z/l.val))
    (small : factor l 2 r Z D ≤ 1/2) : ExceptTop l τ 2 := by
  intro M T T' U U' a b t t' u u' K k w
  choose P S q using fun i => m (a i).old.live (a i).B
  apply transferred hr hz hd f (by decide : 2 ≤ 4) small a P S q _ k w
  refine tendsto_pi_nhds.mpr fun e => tendsto_pi_nhds.mpr fun v => ?_
  have lim := raw_limit (x := a) hl ht u.1
  have z := (tri_limit (tendsto_const_nhds (x := U-U')) (lim e) (lim (v 0))
    (lim (v 1))).const_mul (l.val:ℝ)
  rw [Pi.sub_apply,Pi.sub_apply,out_limit3 hl ht t u e v,out_limit3 hl ht t' u' e v,
    add_sub_add_right_eq_sub,← mul_sub,← tri_sub]
  refine z.congr fun i => ?_
  let y : SmoothedStep l τ r Z := ⟨(a i).sel,P i,S i,q i⟩
  exact (apply_tri y hl ht (U := U) (V := U') ⟨_,u⟩ ⟨_,u'⟩ e v).symm

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge

namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData Continuation VacuumDensity.Mixed
open Susceptibility.SmoothedStep

/-- For every shape, all actual Wilson stages have the same limiting
third derivative tensor. No bound on the sequence of couplings is needed. -/
theorem cubic_limit {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val → RootGauge.UniqueJet l τ 2 := by
  obtain ⟨r,D,Z,hr,hd,hz,g⟩ := transport ht
  refine ⟨RootGauge.threshold r Z D,fun l o hl e => ?_⟩
  obtain ⟨f,m⟩ := g l o hl
  have k := (RootGauge.consequence (by omega) ht hr hz hd.le f m e).1 (cubic_source ht hr hz l)
  exact RootGauge.unique_jet (by omega) ht k (RootGauge.cubic_contraction
    (by omega) ht hr hz hd.le f m (RootGauge.both_small e).1)

end YMCS.Descent
