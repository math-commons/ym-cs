import TaylorBall
import CompactWilson

open Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.WilsonFree
open Vacuum.Angular Vacuum.Germ
open YMCS.LocalTaylor YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.MeanSeries
open YMCS.Evaluation YMCS.SpatialCost YMCS.RowSubstitution YMCS.Ward.Path
noncomputable section
variable {N : Shape} {J : Type} {r K ρ σ : ℝ}

abbrev Six := Bool × Axis

def take (a : Six → ℝ) (b : Bool) : Axis → ℝ := fun i => a (b,i)
def motion (a : Six → ℝ) := put (take a true) * put (take a false)
def reading (ρ : ℝ) (i : Axis) (a : Six → ℝ) : ℂ := ↑(angle (motion a) i / ρ)

lemma take_zero (b : Bool) : take 0 b = 0 := rfl
lemma motion_zero : motion 0 = 1 := by rw [motion,take_zero,take_zero,put_zero,one_mul]
lemma reading_zero (ρ : ℝ) (i : Axis) : reading ρ i 0 = 0 :=
  by simp [reading,motion_zero,angle_one]

lemma motion_at : LinkAt motion 0 := by
  have t (b : Bool) : ContDiffAt ℝ ω (fun a : Six → ℝ => take a b) 0 :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mp contDiffAt_id (b,i)
  have h (b : Bool) : LinkAt (fun a : Six → ℝ => put (take a b)) 0 := by
    intro i j
    exact (put_at i j).comp 0 (t b)
  exact (h true).mul (h false)

lemma reading_at (ρ : ℝ) (i : Axis) : ContDiffAt ℝ ω (reading ρ i) 0 :=
  cx ((contDiffAt_pi.mp (analytic_angle motion_at motion_zero) i).div_const _)

lemma motion_back :
    ∀ᶠ z : Six → ℝ in 𝓝 0, put (angle (motion z)) = motion z := by
  have t : Tendsto motion (𝓝 0) (𝓝 1) := by
    rw [tendsto_subtype_rng,← motion_zero]
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (motion_at i j).continuousAt.tendsto
  exact t.eventually angle_put

structure Recipe (ρ σ : ℝ) where
  pos : 0 < ρ
  rad : 0 < σ
  coeff : Axis → A (Six →₀ ℕ)
  small : ∀ i, ‖coeff i‖ ≤ 1/2
  value : ∀ i, Realizes (reading ρ i) σ (coeff i)
  back : ∀ x : Six → ℝ, (∀ i, |x i| ≤ 1) → put (angle (motion (σ • x))) = motion (σ • x)

theorem recipe_exists {ρ : ℝ} (h : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ, 0 < σ → σ ≤ c → Nonempty (Recipe ρ σ) := by
  have e (i : Axis) := small_cube (reading_at ρ i) (reading_zero ρ i) (by norm_num : (0:ℝ) < 1/2)
  choose R p s using e
  obtain ⟨u,a,b⟩ := Metric.mem_nhds_iff.mp motion_back
  let v := univ.inf' univ_nonempty R
  have hv : 0 < v := by simp [v,p]
  refine ⟨min v (u/2),lt_min hv (half_pos a),?_⟩
  intro σ t l
  have z (i : Axis) := s i σ t.le ((le_min_iff.mp l).1.trans (inf'_le R (mem_univ i)))
  choose T y k using z
  refine ⟨⟨h,t,T,y,k,?_⟩⟩
  intro x hx
  apply b
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos t]
  have m := (pi_norm_le_iff_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)).mpr
    (show ∀ i, ‖x i‖ ≤ 1 by simpa using hx)
  exact (mul_le_of_le_one_right t.le m).trans_lt ((le_min_iff.mp l).2.trans_lt (half_lt_self a))


end
end YMCS.Torus.WilsonFree
