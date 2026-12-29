import PackCost
/-!
# A polynomial factor times six to the rank bounds the required aspect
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

namespace Pack

variable {f : ℕ → ℝ}

lemma radius_poly : Growth 1 radius :=
  (constant (by norm_num : (0:ℝ) ≤ 8)).left degree_poly

lemma Growth.samples (a : Growth 6 f) :
    Growth 6 (fun r => (Arc.count (radius r) (f r):ℝ)) :=
  (((constant (by norm_num : (0:ℝ) ≤ 2)).left radius_poly).left
    (a.add (constant (by norm_num : (0:ℝ) ≤ 1)).six)).ceil

lemma Growth.precision (a : Growth 6 f) :
    Growth 1 (fun r => log (2/Arc.delta (radius r) (f r))) := by
  have q := ((constant (by norm_num : (0:ℝ) ≤ 4)).left (radius_poly.left radius_poly)).left
    a.samples
  have e : (fun r => 2/Arc.delta (radius r) (f r)) =
      (fun r => 4*(radius r * radius r)*(Arc.count (radius r) (f r):ℝ)) := by
    funext r
    have p := one_pos.trans (radius_big r)
    have c := one_pos.trans_le (Arc.count_one (Arc.four r) (a.nn r))
    unfold Arc.delta Arc.span
    field_simp
    norm_num
  have p : Growth 6 (fun r => 2/Arc.delta (radius r) (f r)) := by rw [e]; exact q
  apply p.logs
  intro r
  obtain ⟨d,l⟩ := Arc.delta_bounds (Arc.four r) (a.nn r)
  exact (le_div_iff₀ d).mpr (by linarith [Arc.span_small (Arc.four r)])

lemma Growth.spatial (a : Growth 6 f) :
    Growth 6 (fun r => Arc.expense (radius r) (f r)) :=
  a.add ((a.samples.add (constant (by norm_num : (0:ℝ) ≤ 1)).six).right a.precision)

lemma Growth.freeze (a : Growth 6 f) :
    Growth 6 (fun r => Arc.freeze r (f r)) :=
  (constant (by norm_num : (0:ℝ) ≤ 2)).left (a.add (padding.left log_degree).six)

lemma Growth.aspect (a : Growth 6 f) :
    Growth 6 (fun r => (Arc.height r (f r):ℝ)) := by
  have q := ((constant (by norm_num : (0:ℝ) ≤ 256)).left (degree_poly.left degree_poly)).six
  have s := degree_poly.left a.spatial.spatial.freeze
  have v := (q.add s).ceil.add (constant (by norm_num : (0:ℝ) ≤ 1)).six
  simpa only [Arc.height,Arc.bill,Nat.cast_add,Nat.cast_one,sq] using v

theorem aspect_growth : Growth 6 (fun r => (threshold r:ℝ)) := demand_growth.aspect

theorem aspect_bound : ∃ d : ℕ, ∀ r : ℕ, (threshold r:ℝ) ≤ ((r:ℝ)+2)^d * 6^r :=
  ⟨_,fun r => (aspect_growth.choose_spec r).2⟩

#print axioms radius_poly
#print axioms Growth.samples
#print axioms Growth.precision
#print axioms Growth.spatial
#print axioms Growth.freeze
#print axioms Growth.aspect
#print axioms aspect_growth
#print axioms aspect_bound
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
