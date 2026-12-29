import ArcRead
import DiskAspect
/-!
# From one short thermal reading to a common volume subtraction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Arc
open Metric

variable {f : ℝ → ℝ} {X : ℕ → ℝ}

structure Short (F : Box) (r : ℕ) (t : ℝ) : Prop where
  trace : Trace F
  pos : 0 < t
  ceiling : OneSquare.price F ≤ 2*log (degree r)
  anchor : paid F r t (1/2) (1/2) ≤ log (testPrice r)

lemma cap (a : Trace F) (e : OneSquare.price F ≤ 2*log (degree r))
    (i : 1/4 ≤ t) (j : 1/2 ≤ x) (k : 1/2 ≤ y) : paid F r t x y ≤ 0 := by
  apply sub_nonpos.mpr
  refine (adjusted_upper a i j k).trans ?_
  have p : 0 < t := by linarith
  have q : 0 < x := by linarith
  have g : 0 < y := by linarith
  exact mul_le_mul_of_nonneg_right (by unfold rate; linarith) (by positivity)

lemma Short.of_heat (a : Trace F)
    (w : HeatList (fun s => F (s/4) (1/2) (1/2)) X) (h : 0 < t) (l : t ≤ 1)
    (q : mass (Exterior.thermal X t) ≤ testPrice r) : Short F r (t/4) := by
  have p := log_le_log (one_pos.trans_le (mass_one (thermal_list w h))) q
  rw [log_mass w h] at p
  have b : testPrice r ≤ degree r := by unfold testPrice degree; linarith
  have j := log_le_log (testPrice_pos r) b
  have e : OneSquare.price F ≤ 2*log (degree r) := by
    have g := log_mass_anti w h l
    have z := log_mass_nn w two_pos
    rw [show (2:ℝ)/4 = 1/2 by norm_num] at z
    unfold OneSquare.price
    linarith
  refine ⟨a,by positivity,e,?_⟩
  have d := cap a e le_rfl le_rfl le_rfl
  have s := log_mass_nn w one_pos
  unfold paid OneSquare.adjusted LimitRank.excess at d ⊢
  linarith only [p,mul_le_mul_of_nonneg_left d h.le,mul_le_mul_of_nonneg_left s h.le]

lemma nonnegative_ground (w : HeatList f X) (b : ∀ t, 0 < t → 0 ≤ f t) :
    0 ≤ log (X 0) := by
  by_contra! e
  obtain ⟨s,hs⟩ := exists_gt (max (1:ℝ) ((f 1-log (X 0))/(-log (X 0))))
  have u := (le_max_left _ _).trans hs.le
  have z := (div_lt_iff₀ (neg_pos.mpr e)).mp ((le_max_right _ _).trans_lt hs)
  linarith [log_mass_anti w one_pos u,b s (zero_lt_one.trans_le u)]

lemma adjusted_mass (a : Trace F) (w : HeatList (fun s => OneSquare.adjusted F s x y) X)
    (h : 0 < t) (i : 0 < x) (j : 0 < y) :
    log (mass (Exterior.thermal X t)) ≤ OneSquare.adjusted F t x y := by
  rw [log_mass w h]
  exact sub_le_self _ (mul_nonneg h.le
    (nonnegative_ground w (fun _ b => adjusted_nn a b i j)))

#print axioms Short.of_heat
#print axioms cap
#print axioms nonnegative_ground
#print axioms adjusted_mass
end Arc
end YMCS.Marked.FiniteLevel.ThinDisk
