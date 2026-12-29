import AspectRank

/-!
# The pressure at the top weight is approached at infinite time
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

def topDensity (sp : Spectrum F) (L : ℝ) := log (sp.L L L 0) / (L*L)

def ground (sp : Spectrum F) (z L : ℝ) := L * (log (sp.L L L 0) - z*(L*L))

def EnergySeries (sp : Spectrum F) (z R : ℝ) := Summable (fun n => ground sp z (length R n))

lemma ground_eq (sp : Spectrum F) (z : ℝ) (p : 0 < L) :
    ground sp z L = (topDensity sp L-z)*L^3 := by
  rw [ground,topDensity]
  field_simp

lemma heat_estimate (sp : Spectrum F) (p : 0 < L) (q : L ≤ t) :
    0 ≤ F t L L - t*log (sp.L L L 0) ∧
    F t L L - t*log (sp.L L L 0) ≤ F L L L - L*log (sp.L L L 0) :=
  ⟨sub_nonneg.mpr (log_mass_nn (sp.heat L L p p) (p.trans_le q)),
    log_mass_anti (sp.heat L L p p) p q⟩

lemma time_identity (sp : Spectrum F) (p : 0 < L) (q : 0 < t) :
    dens F t L L - topDensity sp L = (F t L L - t*log (sp.L L L 0))/(t*L*L) := by
  unfold LimitRank.dens topDensity
  field_simp

lemma top_le (sp : Spectrum F) (p : 0 < L) (q : L ≤ t) :
    topDensity sp L ≤ dens F t L L := by
  rw [← sub_nonneg,time_identity sp p (p.trans_le q)]
  exact div_nonneg (heat_estimate sp p q).1 (mul_pos (mul_pos (p.trans_le q) p) p).le

theorem time_limit (sp : Spectrum F) (p : 0 < L) :
    Tendsto (fun T => dens F T L L) atTop (𝓝 (topDensity sp L)) := by
  have u : Tendsto (fun T : ℝ => T*L*L) atTop atTop :=
    (tendsto_id.atTop_mul_const p).atTop_mul_const p
  have y := (tendsto_const_nhds (x:=F L L L - L*log (sp.L L L 0))).div_atTop u
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [eventually_ge_atTop L,y.eventually (gt_mem_nhds e)] with T q w
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (top_le sp p q)),
    time_identity sp p (p.trans_le q)]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (heat_estimate sp p q).2
    (mul_pos (mul_pos (p.trans_le q) p) p).le) w

#print axioms ground_eq
#print axioms heat_estimate
#print axioms time_identity
#print axioms top_le
#print axioms time_limit

end YMCS.Five.Exterior.Slab.AlongTime
