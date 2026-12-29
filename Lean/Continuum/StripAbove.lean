import StripSeparated
/-! A positive first moment and bounded second moment give spectral weight at separated times and a quantitative lower bound above the gap. -/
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

variable {d : ℕ} {μ h : ℝ} {g : ℝ → ℝ} {S : Spectrum F}
  {L : ℕ → ℝ} {P : ℕ → MatrixEntries}

open MeasureTheory
variable {α B : ℝ} {ν : FiniteMeasure Heat}

lemma Control.separated (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) (w : Plane S L P μ h g) (u : Excites S L P μ h α B) (p : 0 ≤ s) :
    s*α - 2*s^2*B ≤ g s - g (2*s) := by
  apply (c.transfer l r w).separated _ u p
  filter_upwards [l.eventually (eventually_gt_atTop 0)] with n a
  exact energy_nn (S.heat _ _ a a) r.speed

theorem Control.positive (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) (w : Plane S L P μ h (heatMoment ν))
    (u : Excites S L P μ h α B) (a : 0 < α) (b : 0 < B) :
    α^2/(2*B) ≤ (spectral ν : Measure ℝ).real (Set.Ici (μ/2)) := by
  let t := α/(4*B)
  have p : 0 < t := by unfold t; positivity
  have i := c.separated l r w u p.le
  rw [positive_time ν p,positive_time ν (by positivity : 0 < 2*t)] at i
  have v : α^2/(2*B) ≤ (spectral ν : Measure ℝ).real (Set.Ioi 0) := by
    refine le_trans ?_ ((spectral_laplace ν).two_times p.le)
    rw [show α^2/(2*B) = 4*(t*α - 2*t^2*B) by unfold t; field_simp; ring]
    exact mul_le_mul_of_nonneg_left i (by norm_num)
  have k := no_positive_band (c.decays l r w)
  have j : Set.Ioi (0:ℝ) ⊆ Set.Ioo (0:ℝ) (μ/2) ∪ Set.Ici (μ/2) := by
    intro x hx
    rcases lt_or_ge x (μ/2) with y|y
    · exact Or.inl ⟨hx,y⟩
    exact Or.inr y
  refine v.trans ((measureReal_mono j).trans ((measureReal_union_le _ _).trans ?_))
  rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr k,zero_add]

theorem Excites.subsequence (e : Excites S L P μ h α B) {φ : ℕ → ℕ} (i : StrictMono φ) :
    Excites S (L ∘ φ) (P ∘ φ) μ h α B :=
  i.tendsto_atTop.eventually e

end Strip

end Exterior
end YMCS.Five
end
