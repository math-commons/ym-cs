import EntropyBinary

/-!
# Recovering a lower bound on the largest weight from thermal entropy
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

open Five.Exterior.OneSquare Five.Exterior.OneSquare.Gibbs.Adjacent
open Five.Exterior.Slab.AlongTime.Pressure (size)
variable {R H : ℝ} {k₀ : ℕ} {o : Mesh 1}

open MeasureTheory

open Five.Exterior.LimitRank
variable {δ ε μ D K₀ A₀ : ℝ}
variable {W₁ : Period → ℝ}
open InfiniteBox.Cylinder (Unsplit UniformSeparation crossSection grow_two Flat)
variable {sp : Five.Exterior.Spectrum (rect P)}

lemma cross_bound (a : 0 < x) (b : x < y) :
    y * log x - y * log y < x - y := by
  have p := a.trans b
  have q := log_lt_sub_one_of_pos (div_pos a p) (ne_of_lt ((div_lt_one p).mpr b))
  rw [Real.log_div a.ne' p.ne'] at q
  have r := mul_lt_mul_of_pos_left q p
  rw [mul_sub y (x/y),mul_div_cancel₀ _ p.ne'] at r
  linarith only [r]

lemma binary_strict (a : 1/2 ≤ x) (b : x < y) (c : y < 1) :
    binary y < binary x := by
  have h : 0 < x := by linarith
  have q := sub_pos.mpr c
  have u := sub_pos.mpr (b.trans c)
  have m := log_le_sub_one_of_pos (div_pos u q)
  rw [Real.log_div u.ne' q.ne'] at m
  have v := mul_le_mul_of_nonneg_left m q.le
  rw [mul_sub (1-y) ((1-x)/(1-y)),mul_div_cancel₀ _ q.ne'] at v
  have z := mul_le_mul_of_nonneg_left (log_le_log u (show 1-x ≤ x by linarith)) (sub_nonneg.mpr b.le)
  unfold binary
  linarith only [cross_bound h b,z,v]

lemma binary_small (a : 1/2 < x) (b : x < 1) : binary x < log 2 := by
  have u := binary_strict le_rfl a b
  rw [binary,binary,show (1:ℝ)-1/2=1/2 by norm_num,Real.log_div one_ne_zero (by norm_num),log_one] at u
  unfold binary
  linarith only [u]

theorem top_share (h : HeatList f X) (g : ConvexOn ℝ (Set.Ioi 0) f) (p : 0 < t)
    (a : 1/2 < x) (b : x < 1) (e : entropy f t ≤ binary x) :
    x ≤ share f X t 0 := by
  have z := (entropy_bounds g p ((heat_smooth h).diff _ p)).1.trans_lt (e.trans_lt (binary_small a b))
  have v := (effective_ge h p).trans_lt ((log_lt_log_iff (exp_pos _) (by norm_num)).mp z)
  have q : (1/2:ℝ) ≤ share f X t 0 := by
    rw [share,div_le_div_iff₀ (by norm_num) (exp_pos _),one_mul]
    rw [heatMass,div_lt_iff₀ (rpow_pos_of_pos h.top _)] at v
    linarith only [v]
  by_contra! y
  exact (binary_strict q y b).not_ge ((binary_floor h p (y.trans b)).trans e)

#print axioms cross_bound
#print axioms binary_strict
#print axioms binary_small
#print axioms top_share

end YMCS.Marked.Stress.Time
