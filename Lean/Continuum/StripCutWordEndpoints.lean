import StripCutWordBound
/-! Endpoint estimates follow by continuity of every finite partial sum. No equality between contact observables and spectral endpoints is required. -/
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
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

lemma close_terms {A : ℕ × ℕ → ℝ} {E : ℕ → ℝ} (p : ∀ i, 0 ≤ A i) (a : 0 < t)
    (b : ∀ s : ℝ, 0 < s → s < t → Summable (term A E s) ∧ ∑' i, term A E s i ≤ C)
    (s : ℝ) (q : s ∈ Set.Icc 0 t) :
    Summable (term A E s) ∧ ∑' i, term A E s i ≤ C := by
  have nn (v : ℝ) (i : ℕ × ℕ) : 0 ≤ term A E v i := mul_nonneg (p i) (exp_pos _).le
  have y (D : Finset (ℕ × ℕ)) : ∑ i ∈ D, term A E s i ≤ C := by
    have v : Continuous (fun r : ℝ => ∑ i ∈ D, term A E r i) := by unfold term; fun_prop
    have w : Set.Ioo 0 t ⊆ {r : ℝ | ∑ i ∈ D, term A E r i ≤ C} := by
      intro r h
      obtain ⟨u,l⟩ := b r h.1 h.2
      exact (u.sum_le_tsum D fun i _ => nn r i).trans l
    rw [← closure_Ioo a.ne] at q
    exact closure_minimal w (isClosed_le v continuous_const) q
  exact ⟨summable_of_sum_le (nn s) y,Real.tsum_le_of_sum_le (nn s) y⟩

def Ends (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) (μ h : ℝ) :=
  ∃ C : ℝ, ∀ᶠ i in atTop, ∀ s ∈ Set.Icc 0 (L i-2*h),
    Summable (pairTerms (P i) (states S L i) μ h (L i) s) ∧ corr S L P μ h i s ≤ C

theorem WordSeries.ends (w : WordSeries S L k μ h P Z) (c : UnitDiagonal Z L h)
    (l : Tendsto L atTop atTop) (m : 0 < μ) (D : Finset ℕ) (z : ℕ → ℂ) :
    Ends S L (direction k P D z) μ h := by
  refine ⟨Mixed.cost D z,?_⟩
  filter_upwards [l.eventually (eventually_gt_atTop 0),
    l.eventually (eventually_gt_atTop (2*h))] with i a v
  have u := S.heat _ _ a a
  intro s q
  refine close_terms (amp_nn (prob_nn u a)) (sub_pos.mpr v) ?_ s q
  intro b p r
  exact ⟨sum_inside u a (mix_bound _ _ fun j => (w.bound i j).1.1) m p r,w.upper c D z i p r⟩

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
