import StripCutWordBandLinkResult
/-! The unit-normalized signed readings give a common explicit prefactor at the given operator rate, even across different widths. -/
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
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

variable {m₀ : ℝ}

lemma Late.first_le (v : Late g k U H₀ ψ φ A ι) (w : Scales α R g L ψ φ)
    (i : ℕ) : step A.data (ι i) 0 ≤ 1 := by
  obtain ⟨_,p,t⟩ := v.behind i 0
  refine le_of_tendsto p ?_
  filter_upwards [t] with a h
  refine le_of_tendsto h (.of_forall fun j => ?_)
  let m := reserve α R (L (φ a)-2*H₀ i-4) (2*0) (ψ j)
  let s := ticksAt α R 1 (ψ j)
  have y : 0 < s := positive_ticks _ _ _ _
  let V := U i (φ a) (ψ j)
  let β := Torus.beta g (α (ψ j))
  obtain ⟨e,f,_⟩ := advanced_at β k V m 0 y
  have c : advanced β k V m s 0 (s-1) ≤ 1 := entry_le_one (w.beta j) k V _ _
  have d : 0 ≤ advanced β k V m s 0 (2*s-1) := by
    rw [advanced_eq (w.beta j)]
    exact midpoint_pos (w.beta j) _ _ _ y
  rw [e] at c
  rw [f] at d
  exact (sub_le_self _ d).trans c

theorem Late.cost_envelope (v : Late g k U H₀ ψ φ A ι) (w : Scales α R g L ψ φ)
    (h : Gap A m₀) (i r : ℕ) (e : 0 < ε) :
    ∀ᶠ a in atTop, ∀ᶠ j in atTop,
    readout g k U H₀ ψ φ i r energy a j < exp (-m₀)^(2*r)+ε := by
  have b := (decay_from_zero h (ι i) (2*r)).trans
    (mul_le_of_le_one_right (pow_pos (exp_pos _) _).le (v.first_le w i))
  have l := (sub_le_self _ (step_decreases A (ι i) (2*r)).1).trans_lt
    (b.trans_lt (lt_add_of_pos_right _ e))
  obtain ⟨_,p,t⟩ := v.smooth i r
  filter_upwards [p.eventually (gt_mem_nhds l),t] with x u q
  filter_upwards [q.eventually (gt_mem_nhds u)] with j y
  exact (w.bounds k U H₀ i r x j).2.2.2.1.trans_lt y

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
