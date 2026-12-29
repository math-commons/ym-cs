import TripleBaseControl

/-!
# The normalized test approaches a known multiple of the log rank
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
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

def multiplierAt (K H : ℝ) := 1+(8*coefficient K/9-1)/H

lemma suitable (p : 0 < r) (K : ℝ) : ∀ᶠ H in atTop, K ≤ H ∧ multiplierAt K H * log r < cap r := by
  have a : Tendsto (multiplierAt K) atTop (𝓝 1) := by
    have w := (tendsto_const_nhds (x:=8*coefficient K/9-1)).div_atTop
      (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id)
    have h := w.const_add 1
    rw [add_zero] at h
    exact h
  have y := a.mul_const (log r)
  rw [one_mul] at y
  exact (eventually_ge_atTop K).and (y.eventually (gt_mem_nhds (log_under p le_rfl)))

lemma wide_strip (h : 3 ≤ H) (v : Uniform (Stress.rect P) z (log d)) :
    Tendsto (fun L => LimitRank.excess (Stress.rect P) z (H*L) (3*L) (3*L))
      atTop (𝓝 (log d)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [v H ε e,eventually_gt_atTop 0] with L a p
  have b : 3*L ∈ Set.Icc L (H*L) := ⟨by linarith,mul_le_mul_of_nonneg_right h p.le⟩
  rw [Real.dist_eq]
  exact a _ ⟨b.1.trans b.2,le_rfl⟩ _ b _ b

theorem total_limit (K : ℝ) (h : 3 ≤ H) (v : Uniform (Stress.rect P) z (log d)) :
    Tendsto (fun L => total (box P L) K H) atTop (𝓝 (multiplierAt K H * log d)) := by
  have b := fixed_extra (show 1 ≤ H by linarith) v
  have w := (wide_strip h v).div_const 9
  have u := ((cubes_converge v).sub (b.div_const H)).add
    (((b.sub w).div_const H).const_mul (coefficient K))
  rw [show log d-log d/H+coefficient K*((log d-log d/9)/H) = multiplierAt K H*log d
    by unfold multiplierAt;ring] at u
  exact u.congr fun L => (total_eq P K H L z (by linarith)).symm

lemma multiple_pos (x : 6 ≤ K) (h : K ≤ H) : 0 < multiplierAt K H := by
  have b : 0 < 8*coefficient K/9-1 := by unfold coefficient;linarith
  have p : 0 < H := by linarith
  exact add_pos one_pos (div_pos b p)

#print axioms suitable
#print axioms wide_strip
#print axioms total_limit
#print axioms multiple_pos

end YMCS.Five.Exterior.Slab.AlongTime.Window
