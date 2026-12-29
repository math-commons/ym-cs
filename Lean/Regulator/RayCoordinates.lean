import RayIndex
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

lemma depth_limit (u : 0 < b) (s R : ℝ) (L : Period) :
    Tendsto (depth b s) (path R b L s) atTop := by
  apply tendsto_atTop.2
  intro k
  refine ⟨b/2,by positivity,k,?_⟩
  intro n e y f r _ p
  change k ≤ depth b s r
  rwa [(nearby u n f r p).1]

lemma scale_limit (u : 0 < b) (s R : ℝ) (L : Period) :
    Tendsto (scale b s) (path R b L s) (𝓝 s) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  refine ⟨min ε (b/2),lt_min e (by positivity),0,?_⟩
  intro n _ y f r _ p
  have t := lt_min_iff.mp f
  change dist (scale b s r) s < ε
  rw [(nearby u n t.2 r p).2]
  exact t.1

lemma exp_scale (l : ℕ+) (s : ℝ) (r : Mesh R) :
    exp (scale (log l.val) s r) = (r.a*((l.val:ℝ)^depth (log l.val) s r))⁻¹ := by
  rw [scale,show -log r.a - ↑(depth (log l.val) s r)*log l.val =
    -(log r.a + ↑(depth (log l.val) s r)*log l.val) by ring,exp_neg,exp_add,
    exp_log r.pos,exp_nat_mul,exp_log (by positivity)]

def coarse (l : ℕ+) (s g : ℝ) (r : Mesh R) := 4*exp (scale (log l.val) s r)/g

lemma coarse_value (l : ℕ+) (s g : ℝ) (r : Mesh R) (p : 0 < g) :
    coarse l s g r * (l.val:ℝ)^depth (log l.val) s r = beta g r.a := by
  rw [coarse,exp_scale,beta]
  have := r.pos
  field_simp

end
end YMCS.Torus.ObservationGrid
