import StripCutWordBandSmall
/-! Quantified passage in the order degree, mesh, volume. Decay in any compact forward band controls all late ratio defects and conversely. -/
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

variable {l v q : ℝ} {r : ℕ}

lemma Late.ratio_of_small (y : Late g k U H₀ ψ φ A ι) (w : Scales α R g L ψ φ)
    (q₀ : 0 ≤ q) (q₁ : q ≤ 1) (h : Exclusion g k U H₀ ψ φ q) (i r : ℕ) :
    step A.data (ι i) (r+2) ≤ q * step A.data (ι i) (r+1) := by
  refine sub_nonpos.mp ((y.defect i r q).nonpos.mpr fun ε p => ?_)
  have e : 0 < ε/3 := by positivity
  have a := h i (q+ε/3) (1-ε/3) (lt_add_of_pos_right _ e) (sub_lt_self _ e) (ε/3) e
  filter_upwards [a,w.room (H₀ i) r] with x u t
  filter_upwards [u,t] with j f d
  rw [d] at f
  exact (late_of_tiny (w.beta j) q₀ q₁ e.le f).trans_lt (by linarith only [p])

lemma Late.small_of_bend (y : Late g k U H₀ ψ φ A ι) (w : Scales α R g L ψ φ)
    (h : 0 < l) (b : v < 1) (e : step A.data (ι i) (r+1) -
      step A.data (ι i) (r+2) < l^r*(1-v)^2*κ) :
    Small g k U H₀ ψ φ i l v κ := by
  obtain ⟨_,p,t⟩ := y.bend i r
  filter_upwards [p.eventually (gt_mem_nhds e),t,w.room (H₀ i) r] with x a c u
  filter_upwards [c.eventually (gt_mem_nhds a),u] with j f d
  rw [d]
  have v₀ : 0 < 1-v := sub_pos.mpr b
  exact tiny_of_late (w.beta j) h.le b.le (by positivity) f

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
