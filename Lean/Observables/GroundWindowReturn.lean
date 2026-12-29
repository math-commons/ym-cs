import GroundWindowBound

/-!
# The ground comparison approaches the logarithm of the rank at every large size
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

lemma vanishing (V : Spectrum (Stress.rect P)) (q : 0 < d)
    (v : Uniform (Stress.rect P) z (log d)) :
    Tendsto (ground V z) atTop (𝓝 0) := by
  obtain ⟨μ,p,w⟩ := v.fast q V.tr
  have t := Cylinder.exp_fades (half_pos p) (√(108*pref d))
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [any_energy V q v p w,t.eventually (gt_mem_nhds e)] with L a b
  rw [Real.dist_eq,sub_zero]
  exact (a 0 q).2.trans_lt b

lemma variation_ground (V : Spectrum (Stress.rect P)) (L z : ℝ) :
    variation V L 0 = ground V z L - ground V z (3*L) / 27 := by
  simp only [variation,length,pow_zero,one_mul,ground]
  ring

theorem ticket_limit (V : Spectrum (Stress.rect P)) (K : ℝ) (q : 0 < d)
    (v : Uniform (Stress.rect P) z (log d)) :
    Tendsto (ticket V K) atTop (𝓝 (log d)) := by
  have a := vanishing V q v
  have b := a.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3))
  have f := ((cubes_converge v).sub a).add ((a.sub (b.div_const 27)).const_mul (coefficient K))
  simp only [zero_div,sub_zero,mul_zero,add_zero] at f
  refine f.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L p
  simp only [Function.comp_apply,id_eq,ticket,entropy_eq V p,variation_ground V L z,cubeValue,ground]
  ring

theorem Budget.ground_iff (b : Budget r K τ N) (p : 0 < g) (a : Candidate g k P)
    (V : Spectrum (Stress.rect P)) (q : 0 < r) :
    (∃ L, 0 < L ∧ ticket V K L ≤ cap r) ↔ Stable (Stress.rect P) r := by
  refine ⟨fun ⟨_,u,w⟩ => b.ground p a V u q w,?_⟩
  rintro ⟨z,d,y,j,v⟩
  obtain ⟨L,u,h⟩ := ((eventually_gt_atTop 0).and
    ((ticket_limit V K y v).eventually (gt_mem_nhds (log_under y j)))).exists
  exact ⟨L,u,le_of_lt h⟩

#print axioms vanishing
#print axioms variation_ground
#print axioms ticket_limit
#print axioms Budget.ground_iff

end YMCS.Five.Exterior.Slab.AlongTime.Window
