import TripletCertificate

/-!
# Every fixed aspect ratio passes at all sufficiently large sizes under stable rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}

lemma cube_difference (P : Period → ℝ) (L z : ℝ) (p : 0 < K) :
    start (box P L) K = cubeValue P z L - cubeValue P z (K*L) / K^3 := by
  simp only [start,diff,LimitRank.excess,LimitRank.dens,box,one_mul,cubeValue,Stress.rect]
  field_simp
  ring

lemma fixed_extra (h : 1 ≤ K) (v : Uniform (Stress.rect P) z (log d)) :
    Tendsto (extra P z K) atTop (𝓝 (log d)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [v K ε e,eventually_gt_atTop 0] with L a p
  have i := le_mul_of_one_le_left p.le h
  rw [Real.dist_eq]
  exact a _ ⟨i,le_rfl⟩ _ ⟨le_rfl,i⟩ _ ⟨le_rfl,i⟩

lemma log_under (p : 0 < d) (b : d ≤ r) : log d < cap r :=
  log_lt_log (by exact_mod_cast p) ((Nat.cast_le.mpr b).trans_lt
    (lt_add_of_pos_right _ (by norm_num)))

theorem late (h : 1 ≤ K) (v : Stable (Stress.rect P) r) :
    ∀ᶠ L in atTop, start (box P L) K < cap r ∧ K*cost (box P L) K < cap r := by
  obtain ⟨z,d,p,b,w⟩ := v
  have t : 0 < K := one_pos.trans_le h
  have y := (cubes_converge w).comp (tendsto_id.const_mul_atTop t)
  have a := (cubes_converge w).sub (y.div_const (K^3))
  have j := (fixed_extra h w).sub (y.div_const (K^2))
  have o := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast p)
  have m (n : ℕ) : log d - log d / K^n < cap r :=
    (sub_le_self _ (div_nonneg o (by positivity))).trans_lt (log_under p b)
  filter_upwards [a.eventually (gt_mem_nhds (m 3)),j.eventually (gt_mem_nhds (m 2))]
    with L u e
  rw [cube_difference P L z t,value_identity P L z t]
  exact ⟨u,e⟩

#print axioms cube_difference
#print axioms fixed_extra
#print axioms log_under
#print axioms late

end YMCS.Five.Exterior.Slab.AlongTime.Window
