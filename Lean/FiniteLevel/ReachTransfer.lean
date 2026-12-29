import ReachSpacing
/-!
# Analytic continuation with a narrow input interval and a fixed target
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Metric Arc
lemma propagate {f : ℂ → ℂ} (a : 4 ≤ R) (o : R ≤ S) (b : 0 ≤ D)
    (d : DifferentiableOn ℂ f (closedBall 0 1))
    (m : ∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ 1)
    (e : ∀ h : ℝ, 0 ≤ h → h ≤ span S → ‖f h‖ ≤ exp (-fare R S D))
    (u : 0 ≤ x) (v : x ≤ slope R) : ‖f x‖ ≤ exp (-D) := by
  have p := span_pos (a.trans o)
  have l := span_small a
  have k := count_one a b
  have j := (step_bounds a o b).1
  have y : (count R D:ℝ)*spacing R S D = span S :=
    mul_div_cancel₀ _ (zero_lt_one.trans_le k).ne'
  have n : exp (-D) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have c : Grid f (count R D) (spacing R S D) (span R) (slope R) (exp (-fare R S D)) := by
    refine ⟨d,m,?_,j,y.le.trans (nested a o),l,?_,(slope_bounds (by linarith)).2.le,(exp_pos _).le,?_⟩
    · intro i g
      exact e _ (by positivity)
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g.le) j.le).trans_eq y)
    · have q := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) a
      unfold slope
      linarith
    · rw [paid_step a o b]
      linarith [nested a o,mul_le_of_le_one_left j.le n,(step_bounds a o b).2]
  refine (c.bound u v).trans ?_
  rw [paid_step a o b]
  have q : (count R D:ℝ)*(exp (-D)*spacing R S D/2) ≤ exp (-D)/2 := by
    rw [show (count R D:ℝ)*(exp (-D)*spacing R S D/2) =
      exp (-D)*((count R D:ℝ)*spacing R S D)/2 by ring,y]
    gcongr
    exact mul_le_of_le_one_right (exp_pos _).le (by linarith [nested a o])
  linarith [remainder (D:=D) a]

theorem transfer {f : ℝ → ℝ} (a : 4 ≤ R) (o : R ≤ S) (b : 0 ≤ D)
    (m : Lifts R 1 f)
    (e : ∀ y : ℝ, 1/2 ≤ y → y ≤ 1/2+span S → |f y| ≤ exp (-fare R S D))
    (u : 1 ≤ x) (v : 4*x ≤ R) : |f x| ≤ exp (-D) := by
  have q : 1 < R := by linarith
  obtain ⟨g,d,k,l⟩ := m
  obtain ⟨j,t⟩ := node_bounds q u v
  have s := span_small (a.trans o)
  have eq : ∀ h : ℝ, 0 ≤ h → h < 1 → ‖g h‖ = |f (width R h)| := by
    intro h c z
    rw [l _ c z,Complex.norm_real,Real.norm_eq_abs]
  have z := eq _ j (t.trans_lt (slope_bounds q).2)
  rw [node_width q u] at z
  rw [← z]
  refine propagate a o b d k ?_ j t
  intro h i w
  have hs : h < 1 := by linarith
  rw [eq h i hs]
  exact e _ (width_half q i hs) (upper_width q s i w)

#print axioms propagate
#print axioms transfer
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
