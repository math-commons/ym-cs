import AspectEnergy

/-!
# Summable ground energy corrections identify the infinite-volume pressure
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

theorem EnergySeries.top_limit (s : EnergySeries sp z R) (p : 0 < R) :
    Tendsto (fun n => topDensity sp (length R n)) atTop (𝓝 z) := by
  have q : Tendsto (fun n => length R n^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp (grows p)
  have a := (Summable.tendsto_atTop_zero s).div_atTop q
  have b := a.add_const z
  rw [zero_add] at b
  refine b.congr fun n => ?_
  rw [ground_eq sp z (long p n),mul_div_cancel_right₀ _
    (pow_ne_zero _ (long p n).ne'),sub_add_cancel]

lemma EnergySeries.lower (s : EnergySeries sp z R) (p : 0 < R)
    (i : 0 < t) (j : 0 < x) (k : 0 < y) : z ≤ dens F t x y := by
  refine le_of_tendsto (s.top_limit p) ?_
  filter_upwards [(grows p).eventually (eventually_ge_atTop t),
    (grows p).eventually (eventually_ge_atTop x),(grows p).eventually (eventually_ge_atTop y)]
    with n a b c
  exact (top_le sp (long p n) le_rfl).trans (dens_anti sp.tr i j k a b c)

lemma EnergySeries.nn (s : EnergySeries sp z R) (p : 0 < R) (i : 0 < L) :
    0 ≤ ground sp z L := by
  have w : z ≤ topDensity sp L := ge_of_tendsto (time_limit sp i)
    ((eventually_gt_atTop 0).mono fun _ e => s.lower p e i i)
  rw [ground_eq sp z i]
  exact mul_nonneg (sub_nonneg.mpr w) (by positivity)

theorem EnergySeries.bulk (s : EnergySeries sp z R) (p : 0 < R) :
    Tendsto (fun t => dens F t t t) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨n,u⟩ := ((s.top_limit p).eventually (gt_mem_nhds (show z < z+ε by linarith))).exists
  have q := long p n
  filter_upwards [eventually_ge_atTop (length R n),
    (time_limit sp q).eventually (gt_mem_nhds u)] with T a b
  have i := q.trans_le a
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (s.lower p i i i))]
  exact sub_lt_iff_lt_add'.mpr ((dens_anti sp.tr i q q le_rfl a a).trans_lt b)

#print axioms EnergySeries.top_limit
#print axioms EnergySeries.lower
#print axioms EnergySeries.nn
#print axioms EnergySeries.bulk

end YMCS.Five.Exterior.Slab.AlongTime
