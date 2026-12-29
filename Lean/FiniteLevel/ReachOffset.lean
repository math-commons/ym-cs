import SpanHybrid
/-!
# A spatial heat trace with a constant normalization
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

open Metric
theorem lifts_offset (v : HeatList f X)
    (a : 1 < R) (C : ℝ) (e : ∀ x, 1/4 ≤ x → f x ≤ C) :
    Lifts R (exp C) (fun x => exp (f x)) := by
  have d : DifferentiableOn ℂ (point R) (closedBall 0 1) := by
    unfold point
    intro z q
    have n := disk_unit a q
    apply DifferentiableAt.differentiableWithinAt
    fun_prop
  have hp {z : ℂ} (h : z ∈ closedBall (0:ℂ) 1) : point R z ∈ rightPlane :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (disk_right a h)
  refine ⟨continuation X ∘ point R,v.analytic.differentiableOn.comp d (fun _ h => hp h),
    fun _ h => (v.upper _ (hp h)).trans (exp_le_exp.mpr (e _ (disk_right a h))),?_⟩
  intro h i j
  rw [Function.comp_apply,point_eq]
  exact v.read ((by norm_num : (0:ℝ) < 1/2).trans_le (width_half a i j))


theorem lifts_discount (v : HeatList f X) (a : 1 < R) (C : ℝ)
    (e : ∀ x, 1/4 ≤ x → f x ≤ C) :
    Lifts R 1 (fun x => exp (f x-C)) := by
  simpa only [div_self (exp_pos C).ne',exp_sub] using
    (lifts_offset v a C e).div _ (exp_pos C)

lemma turn_heat (a : Trace F) (i : 0 < t) (j : 0 < x) :
    ∃ X, HeatList (fun y => F t x y) X := by
  obtain ⟨X,w⟩ := a.lists i j
  refine ⟨X,w.1,w.2.1,?_⟩
  intro y h
  dsimp only
  rw [a.turn i j h]
  exact w.2.2 _ h

#print axioms lifts_offset
#print axioms lifts_discount
#print axioms turn_heat
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
