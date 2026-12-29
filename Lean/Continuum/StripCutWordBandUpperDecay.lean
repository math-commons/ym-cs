import StripCutWordBandTail
/-! A mass gap gives the same exponential rate for both single-link tests after each fixed delay. -/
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

theorem Late.decays (v : Late g k U H₀ ψ φ A ι) (w : Scales α R g L ψ φ)
    (h : Gap A m₀) :
    Decays g k U H₀ ψ φ speed m₀ ∧ Decays g k U H₀ ψ φ energy m₀ := by
  have y (i : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∀ᶠ a in atTop, ∀ᶠ j in atTop,
      readout g k U H₀ ψ φ i r speed a j < C*exp (-m₀)^(2*r) ∧
      readout g k U H₀ ψ φ i r energy a j < C*exp (-m₀)^(2*r) := by
    let C := max 1 (step A.data (ι i) 0+1)
    refine ⟨C,lt_max_of_lt_left one_pos,fun r => ?_⟩
    have e : step A.data (ι i) 0 < C := lt_max_of_lt_right (by linarith)
    have f : step A.data (ι i) (2*r) < C*exp (-m₀)^(2*r) :=
      (decay_from_zero h _ _).trans_lt (by rw [mul_comm C]; exact mul_lt_mul_of_pos_left e (pow_pos (exp_pos _) _))
    have k₀ := (sub_le_self _ (step_decreases A (ι i) (2*r)).1).trans_lt f
    obtain ⟨_,p,q⟩ := v.behind i r
    obtain ⟨_,u,t⟩ := v.smooth i r
    filter_upwards [p.eventually (gt_mem_nhds f),q,u.eventually (gt_mem_nhds k₀),t]
      with a b c d l
    filter_upwards [c.eventually (gt_mem_nhds b),l.eventually (gt_mem_nhds d)] with j o z
    have g₀ := w.bounds k U H₀ i r a j
    exact ⟨g₀.2.1.trans_lt o,g₀.2.2.2.1.trans_lt z⟩
  constructor
  · intro i
    obtain ⟨C,p,t⟩ := y i
    exact ⟨C,p,fun r => (t r).mono fun _ f => f.mono fun _ a => a.1⟩
  intro i
  obtain ⟨C,p,t⟩ := y i
  exact ⟨C,p,fun r => (t r).mono fun _ f => f.mono fun _ a => a.2⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
