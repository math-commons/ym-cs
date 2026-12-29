import SquareCover

/-!
# Propagation from the dyadic time to every longer time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}

lemma tail_eq_rest (h : HeatList f X) (a : 0 < t) :
    tail X 1 t = rest X 1 t / X 0 ^ t :=
  ((h.rest_sum 1 a).hasSum.div_const (X 0 ^ t)).tsum_eq

lemma tail_later (h : HeatList f X) (a : 0 < s) (b : s ≤ t) (u : Above X 1 μ) :
    tail X 1 t ≤ exp (-μ*(t-s)) * tail X 1 s := by
  rcases b.eq_or_lt with rfl|b
  · simp
  have w := sub_pos.mpr b
  have c : Summable (fun i => thermal X t (i+1)) :=
    (summable_nat_add_iff 1).mpr (thermal_list h (a.trans b)).sum
  have d : Summable (fun i => thermal X s (i+1)) :=
    (summable_nat_add_iff 1).mpr (thermal_list h a).sum
  refine hasSum_le ?_ c.hasSum (d.hasSum.mul_left _)
  intro i
  have v : thermal X t (i+1) = thermal X (t-s) (i+1) * thermal X s (i+1) := by
    unfold thermal
    rw [div_mul_div_comm,← Real.rpow_add_of_nonneg (h.1 _) w.le a.le,← Real.rpow_add h.top,
      sub_add_cancel]
  rw [v]
  exact mul_le_mul_of_nonneg_right (u.term h w (by omega)) ((thermal_list h a).nn _)

lemma window_drop (h : HeatList f X) (a : 0 < s) (b : s ≤ t)
    (d : rest X 1 s / X 0 ^ s ≤ exp (-μ*s)/162) (u : Above X 1 μ) :
    2*f t - f (2*t) ≤ 2*exp (-μ*t) := by
  have ht := a.trans_le b
  have q := (tail_later h a b u).trans (mul_le_mul_of_nonneg_left
    ((tail_eq_rest h a).le.trans d) (exp_pos _).le)
  rw [← mul_div_assoc,← exp_add,show -μ*(t-s) + -μ*s = -μ*t by ring] at q
  have v := log_le_sub_one_of_pos (one_pos.trans_le (mass_one (thermal_list h ht)))
  rw [log_mass h ht] at v
  have l := mass_split h 1 ht
  rw [Nat.cast_one] at l
  linarith only [v,l,q,log_mass_nn h (by positivity : 0 < 2*t),exp_pos (-μ*t)]

def AxisDecay (F : Box) (μ : ℝ) :=
  ∀ K : ℝ, ∀ᶠ L in atTop, ∀ x ∈ Set.Icc L (K*L), ∀ y ∈ Set.Icc L (K*L),
    ∀ t ≥ L, 2*F t x y - F (2*t) x y ≤ 2*exp (-μ*L)

theorem SquareAt.axis (a : Trace F) (v : SquareAt F R α) (p : 0 < μ) (k : μ < α) :
    AxisDecay F μ := by
  intro K
  filter_upwards [v.windows a p k K] with L w
  obtain ⟨s,h,i,b⟩ := w
  intro x hx y hy t g
  obtain ⟨X,f⟩ := a.lists ((h.trans_le i).trans_le hx.1) ((h.trans_le i).trans_le hy.1)
  obtain ⟨d,u⟩ := b x hx y hy X f
  exact (window_drop f h (i.trans g) d u).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left g (neg_nonpos.mpr p.le))) (by norm_num))

#print axioms tail_eq_rest
#print axioms tail_later
#print axioms window_drop
#print axioms SquareAt.axis

end YMCS.Five.Exterior.Slab
