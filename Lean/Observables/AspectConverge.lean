import AspectSandwich

/-!
# Extract the integer from the limiting two-volume measurement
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

lemma ratio_grows : Tendsto ratio atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop
    (by norm_num : (0:ℝ) < 12)

lemma boosted (u : 0 < R) (p : 0 < μ) (c : 0 < C) :
    Tendsto (fun n => ratio n * (C*exp (-μ*length R n))) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 μ p).comp
    (grows u)).const_mul (12*C/R)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => mul_nonneg (ratio_pos n).le (mul_pos c (exp_pos _)).le) (fun n => ?_)
  simp only [Function.comp_apply,rpow_one,ratio,length]
  field_simp
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma cubes_converge (v : Uniform (Stress.rect P) z (log d)) :
    Tendsto (cubeValue P z) atTop (𝓝 (log d)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [v 1 ε e] with L y
  have r : L ∈ Set.Icc L (1*L) := by simp
  rw [Real.dist_eq,cubeValue,show L^3 = L*L*L by ring]
  exact y _ r _ r _ r

lemma long_converge (V : Spectrum (Stress.rect P)) (q : 0 < d)
    (v : Uniform (Stress.rect P) z (log d)) (u : 0 < R) :
    Tendsto (fun n => extra P z (ratio n) (length R n)) atTop (𝓝 (log d)) := by
  obtain ⟨μ,p,w⟩ := v.fast q V.tr
  have b := (grows u).eventually (any_energy V q v p w)
  have t := boosted u (half_pos p) (Real.sqrt_pos.mpr (mul_pos (by norm_num : (0:ℝ) < 108) (pref_pos d)))
  have i := t.const_sub (log d)
  have j := ((cubes_converge v).comp (grows u)).add t
  rw [sub_zero] at i
  rw [add_zero] at j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' i j ?_ ?_
  · exact b.mono fun n e => extra_lower V (long u n) (ratio_pos n) q e
  exact b.mono fun n e => extra_upper V (long u n) (by linarith only [tall n]) (e 0 q).2

theorem read_rank (h : Trace (Stress.rect P)) (q : 0 < d)
    (v : Uniform (Stress.rect P) z (log d)) (u : 0 < R) :
    Tendsto (fun n => ratio n * bill P R n) atTop (𝓝 (log d)) := by
  obtain ⟨V⟩ := spectra h
  have m := (cubes_converge v).comp (ratio_grows.atTop_mul_atTop₀ (grows u))
  have t := (long_converge V q v u).sub (m.div_atTop (ratio_grows.atTop_mul_atTop₀ ratio_grows))
  rw [sub_zero] at t
  refine t.congr fun n => ?_
  rw [bill,value_identity P _ z (ratio_pos n),sq]
  rfl

#print axioms ratio_grows
#print axioms boosted
#print axioms cubes_converge
#print axioms long_converge
#print axioms read_rank

end YMCS.Five.Exterior.Slab.AlongTime
