import DiskTrace
/-!
# Explicit propagation under interchange of one pair of directions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

variable {F : ℝ → ℝ → ℝ}

theorem Cross.disk (v : Cross F) (a : 1 < R) (r : ℕ) :
    ∃ f : ℝ → ℂ → ℂ, Family f ∧ ∀ t, 1/2 ≤ t → ∀ x : ℝ, 0 ≤ x → x < 1 →
      ‖f t x‖ = curve F r t (width R x) := by
  have h (t : ℝ) : Lifts R 1 (curve F r (max (1/2) t)) := v.lift a (le_max_left _ _) r
  unfold Lifts at h
  choose f b c d using h
  have e (t : ℝ) (u : 1/2 ≤ t) (x : ℝ) (i : 0 ≤ x) (j : x < 1) :
      ‖f t x‖ = curve F r t (width R x) := by
    have w := (v.rows _ (width_half a i j)).choose_spec
    rw [d t x i j,max_eq_right u,Complex.norm_real,Real.norm_eq_abs,curve,
      abs_of_nonneg (wedge_nn w (by linarith : 0 < t) _)]
  refine ⟨f,⟨fun t _ _ => ⟨b t,c t⟩,?_⟩,e⟩
  intro s t u l _ x i j
  rw [e t (u.trans l) x i j,e s u x i j]
  exact wedge_cool (v.rows _ (width_half a i j)).choose_spec (by linarith) l _

theorem Cross.move (v : Cross F) (a : 1 < R) (b : 1/2 ≤ s) (c : s ≤ 3/4)
    (e : Budget R D K B) (q : curve F r s (1/2) ≤ exp (-priceAt K B 0))
    (i : 1 ≤ x) (j : 4*x ≤ R) : curve F r (s+1/4) x ≤ exp (-D) := by
  obtain ⟨f,d,t⟩ := v.disk a r
  have z : ‖f s 0‖ ≤ exp (-priceAt K B 0) := by
    simpa only [Complex.ofReal_zero] using (t s b 0 le_rfl zero_lt_one).trans_le
      (by rwa [width_zero])
  obtain ⟨u,l⟩ := node_bounds a i j
  have h := d.propagate b c e z u l
  rw [t _ (by linarith) _ u (l.trans_lt (slope_bounds a).2),node_width a i] at h
  exact h

#print axioms Cross.disk
#print axioms Cross.move

end YMCS.Marked.FiniteLevel.ThinDisk
