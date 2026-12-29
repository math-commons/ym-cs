import ScalingLimit
import LevelStates
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The actual continuum candidates have separately convex logs and cyclic symmetry. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ObservationGrid Torus.ShortTrace

variable {f : ℝ → ℝ} {X : ℕ → ℝ} {t x y R g : ℝ} {k : ℤ} {P : Period → ℝ}

theorem heat_convex (a : HeatList f X) : ConvexOn ℝ (Set.Ioi 0) f := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy u v hu hv h
  simp only [smul_eq_mul]
  have p : 0 < x := hx
  have q : 0 < y := hy
  have t : 0 < u*x + v*y := by
    rcases hu.eq_or_lt with r|r
    · rw [← r,zero_add] at h
      rw [← r,h,zero_mul,zero_add,one_mul]
      exact q
    exact add_pos_of_pos_of_nonneg (mul_pos r p) (mul_nonneg hv q.le)
  have sum (w : ℝ) (z : ℝ) (b : 0 < w) :
      HasSum (fun j : ShortTrace.support X => exp (-w * energy X j.val - z))
        (exp (f w - z)) := by
    simp only [exp_sub]
    exact (a.states b).div_const _
  have bound (j : ShortTrace.support X) :
      exp (-(u*x+v*y) * energy X j.val - (u*f x+v*f y)) ≤
        u*exp (-x * energy X j.val - f x) + v*exp (-y * energy X j.val - f y) := by
    rw [show -(u*x+v*y) * energy X j.val - (u*f x+v*f y) =
        u*(-x*energy X j.val-f x)+v*(-y*energy X j.val-f y) by ring]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hu hv h
  have l := hasSum_le bound (sum _ _ t)
    (((sum _ _ p).mul_left u).add ((sum _ _ q).mul_left v))
  simp only [sub_self,exp_zero,mul_one,h,exp_le_one_iff,sub_nonpos] at l
  exact l

abbrev Box := ℝ → ℝ → ℝ → ℝ
def box (P : Period → ℝ) (R : ℝ) : Box := fun t x y => P (cell (t*R) (x*R) (y*R))

structure Trace (F : Box) : Prop where
  turn : ∀ {t x y : ℝ}, 0 < t → 0 < x → 0 < y → F t x y = F y t x
  lists : ∀ {x y : ℝ}, 0 < x → 0 < y → ∃ X, HeatList (fun t => F t x y) X

theorem actual_trace (hg : 0 < g) (w : Candidate g k P) (hR : 0 < R) (z : ℝ) :
    Trace (box (slide P z) R) := by
  obtain ⟨f,_,_,u,_,a⟩ := Descent.common_profile k hg
  have eq := u _ w
  have id (t x y : ℝ) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
      slide P z (cell t x y) = slide f z (cell t x y) := by
    rw [slide,slide,eq (cell_live ht hx hy)]
  constructor
  · intro t x y ht hx hy
    obtain ⟨_,d,p,s,v⟩ := w
    unfold box slide
    rw [v.cycles p s hg _ _ _ (mul_pos ht hR) (mul_pos hx hR) (mul_pos hy hR)]
    congr 1
    change (t*R)*(x*R)*(y*R)*z = (y*R)*(t*R)*(x*R)*z
    ring
  intro x y hx hy
  obtain ⟨Y,b,_⟩ := a z _ _ (mul_pos hx hR) (mul_pos hy hR)
  refine ⟨fun j => Y j ^ R,fun i => rpow_nonneg (b.1 i) _,
    fun i j e => rpow_le_rpow (b.1 j) (b.2.1 e) hR.le,?_⟩
  intro t ht
  change HasSum (fun i => (Y i ^ R) ^ t) (exp (slide P z (cell (t*R) (x*R) (y*R))))
  rw [id _ _ _ (mul_pos ht hR) (mul_pos hx hR) (mul_pos hy hR)]
  simp_rw [← Real.rpow_mul (b.1 _),mul_comm R t]
  exact b.2.2 _ (mul_pos ht hR)

theorem Trace.convex {F : Box} (w : Trace F) (hx : 0 < x) (hy : 0 < y) :
    ConvexOn ℝ (Set.Ioi 0) (fun t => F t x y) :=
  heat_convex (w.lists hx hy).choose_spec

end YMCS.Five
end
