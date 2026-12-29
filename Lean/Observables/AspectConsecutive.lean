import AspectSuccessive

/-!
# Equivalent criterion from one sequence of elongated boxes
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

lemma reduced_sum (P : Period → ℝ) (u : 0 < R) :
    consecutive P R ↔ Summable (fun i => measure P R i / ratio i) := by
  constructor
  · intro h
    refine (Summable.mul_left (54/53) h).congr fun i => ?_
    rw [drop_measure P u]
    ring
  intro h
  exact (h.mul_left (53/54)).congr fun i => (drop_measure P u i).symm

lemma consecutive_of_bound (h : Trace (Stress.rect P)) (u : 0 < R)
    (b : ∀ᶠ i in atTop, measure P R i ≤ B) : consecutive P R := by
  rw [reduced_sum P u]
  refine Summable.of_norm_bounded_eventually (inv_ratio_sum B) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [b] with i e
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (measure_nn h u i) (ratio_pos i).le)]
  exact div_le_div_of_nonneg_right e (ratio_pos i).le

theorem consecutive_iff (p : 0 < g) (a : Candidate g k P) (u : 0 < R) :
    consecutive P R ↔ StableRank P := by
  refine ⟨fun h => (h.prices p a u).rank p a u,?_⟩
  rintro ⟨_,d,q,v⟩
  have h := Band.raw_trace p a
  exact consecutive_of_bound h u
    (((measure_limit h q v u).eventually (gt_mem_nhds (lt_add_one (log d)))).mono
      fun _ e => le_of_lt e)

theorem consecutive.identify (h : consecutive P R) (p : 0 < g) (a : Candidate g k P)
    (u : 0 < R) :
    ∃ z d, 0 < (d:ℕ) ∧ Uniform (Stress.rect P) z (log d) ∧
      Tendsto (measure P R) atTop (𝓝 (log d)) := by
  obtain ⟨z,d,q,v⟩ := (consecutive_iff p a u).mp h
  exact ⟨z,d,q,v,measure_limit (Band.raw_trace p a) q v u⟩

#print axioms reduced_sum
#print axioms consecutive_of_bound
#print axioms consecutive_iff
#print axioms consecutive.identify

end YMCS.Five.Exterior.Slab.AlongTime
