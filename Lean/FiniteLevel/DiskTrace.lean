import DiskNewton
/-!
# Extending the exterior sum in one spatial direction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Metric

theorem lifts_heat {f : ℝ → ℝ} {X : ℕ → ℝ} (v : HeatList f X)
    (a : 1 < R) (e : ∀ x, 1/4 ≤ x → f x ≤ 0) :
    Lifts R 1 (fun x => exp (f x)) := by
  have d : DifferentiableOn ℂ (point R) (closedBall 0 1) := by
    unfold point
    intro z q
    have n := disk_unit a q
    apply DifferentiableAt.differentiableWithinAt
    fun_prop
  have hp {z : ℂ} (h : z ∈ closedBall (0:ℂ) 1) : point R z ∈ rightPlane :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (disk_right a h)
  refine ⟨continuation X ∘ point R,v.analytic.differentiableOn.comp d (fun _ h => hp h),
    fun _ h => (v.upper _ (hp h)).trans (exp_le_one_iff.mpr (e _ (disk_right a h))),?_⟩
  intro h i j
  rw [Function.comp_apply,point_eq]
  exact v.read ((by norm_num : (0:ℝ) < 1/2).trans_le (width_half a i j))

structure Cross (F : ℝ → ℝ → ℝ) : Prop where
  rows : ∀ x, 1/2 ≤ x → ∃ X, HeatList (fun t => F t x) X
  cols : ∀ t, 1/2 ≤ t → ∃ X, HeatList (F t) X
  cap : ∀ t, 1/2 ≤ t → ∀ x, 1/4 ≤ x → F t x ≤ 0

variable {F : ℝ → ℝ → ℝ}

def curve (F : ℝ → ℝ → ℝ) (r : ℕ) (t x : ℝ) :=
  wedge (fun s => F s x) (r+1) t

lemma Cross.lift (v : Cross F) (a : 1 < R) (b : 1/2 ≤ t) (r : ℕ) :
    Lifts R 1 (curve F r t) := by
  unfold curve wedge
  refine lifts_coeff (P:= fun x m => exp (F (m*t) x)) ?_ r
  intro m i
  have j : 1/2 ≤ (m:ℝ)*t :=
    b.trans (le_mul_of_one_le_left (by linarith) (by exact_mod_cast i))
  exact lifts_heat (v.cols _ j).choose_spec a (v.cap _ j)

#print axioms lifts_heat
#print axioms Cross.lift

end YMCS.Marked.FiniteLevel.ThinDisk
