import StripPlaneGap
/-! Scalar inputs permit mesh rounding, signed vacuum subtraction, and any positive trace scale. No column or operator hypothesis enters here. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}

def power (X : ℕ → ℝ) (a : ℝ) := fun j => X j ^ a
def traceAt (X : ℕ → ℝ) (a : ℝ) := ∑' j, power X a j

structure Data (f : ℝ → ℝ) (W : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ W i j
  down : ∀ i, Antitone (W i)
  samples : ∀ t : ℝ, 0 < t → ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
    (∀ᶠ i in atTop, Summable (power (W i) (u i))) ∧
    Tendsto (fun i => traceAt (W i) (u i)) atTop (𝓝 (exp (f t)))

theorem of_frames (e : ∀ i, ShortTrace.Frame f i (W i))
    (q : ∀ t : ℝ, 0 < t → ContinuousAt f t) : Data f W := by
  refine ⟨fun i => (e i).1,fun i => (e i).2.2.1,?_⟩
  intro t p
  exact ⟨instant t,time_limit p,(sampled e p).mono fun _ h => h.1,total_limit e p (q _ p)⟩

theorem Data.restrict (d : Data f W) (e : Tendsto φ atTop atTop) :
    Data f (W ∘ φ) := by
  refine ⟨fun i => d.nn _,fun i => d.down _,?_⟩
  intro t p
  obtain ⟨u,w,s,l⟩ := d.samples t p
  exact ⟨u ∘ φ,w.comp e,e.eventually s,l.comp e⟩

lemma Data.price (d : Data f W) (p : 0 < t) :
    ∃ (u : ℕ → ℝ) (B : ℝ), Tendsto u atTop (𝓝 t) ∧
      ∀ᶠ i in atTop, 0 < u i ∧ ∀ j, (W i j ^ u i)^2 ≤ envelope B j := by
  obtain ⟨u,w,s,l⟩ := d.samples t p
  refine ⟨u,exp (f t)+1,w,?_⟩
  filter_upwards [s,w.eventually (lt_mem_nhds p),l.eventually (gt_mem_nhds (lt_add_one _))]
    with i q r h
  refine ⟨r,fun j => ?_⟩
  have n : ∀ j, 0 ≤ power (W i) (u i) j := fun j => rpow_nonneg (d.nn i j) _
  have y : Antitone (power (W i) (u i)) := fun _ j e =>
    rpow_le_rpow (d.nn i j) (d.down i e) r.le
  exact pow_le_pow_left₀ (n j) ((rank_bound n y q.hasSum j).trans
    (div_le_div_of_nonneg_right h.le (by positivity))) 2

lemma sandwich_power (k : 0 ≤ x) (p : 0 < a) (l : 2*a ≤ t) (r : t ≤ 2*b) :
    x^t ≤ (x^a)^2 + (x^b)^2 := by
  rw [← rpow_mul_natCast k,← rpow_mul_natCast k,Nat.cast_ofNat,mul_comm a,mul_comm b]
  rcases le_total x 1 with h|h
  · exact le_add_of_le_of_nonneg (rpow_le_rpow_of_exponent_ge' k h (by positivity) l)
      (rpow_nonneg k _)
  exact le_add_of_nonneg_of_le (rpow_nonneg k _) (rpow_le_rpow_of_exponent_le h r)

theorem Data.bound (d : Data f W) (p : 0 < t) (q : Tendsto u atTop (𝓝 t)) :
    ∃ D : ℕ → ℝ, (∀ j, 0 ≤ D j) ∧ Summable D ∧
      ∀ᶠ i in atTop, ∀ j, ‖W i j ^ u i‖ ≤ D j := by
  obtain ⟨v,B,r,h⟩ := d.price (show 0 < t/3 by positivity)
  obtain ⟨w,A,l,k⟩ := d.price p
  refine ⟨fun j => envelope B j + envelope A j,fun j => add_nonneg (sq_nonneg _) (sq_nonneg _),
    price_rank.add price_rank,?_⟩
  filter_upwards [h,k,Tendsto.eventually_lt (r.const_mul 2) q (by linarith),
    Tendsto.eventually_lt q (l.const_mul 2) (by linarith)] with i c e b a
  intro j
  rw [Real.norm_of_nonneg (rpow_nonneg (d.nn i j) _)]
  exact (sandwich_power (d.nn i j) c.1 b.le a.le).trans (add_le_add (c.2 j) (e.2 j))

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
