import StripEnvelope
/-! Select a convergent subsequence for all real separations at once. Its limiting function is the moment function of a positive measure on [0,1]. -/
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

lemma Control.subsequence (c : Control S L P μ h) {φ : ℕ → ℕ} (i : StrictMono φ) :
    Control S (L ∘ φ) (P ∘ φ) μ h := by
  rcases c with ⟨C,b⟩|⟨u,v⟩
  · exact Or.inl ⟨C,i.tendsto_atTop.eventually b⟩
  refine Or.inr ⟨fun _ p => i.tendsto_atTop.eventually (u _ p),?_⟩
  intro s p
  obtain ⟨C,b⟩ := v _ p
  exact ⟨C,i.tendsto_atTop.eventually b⟩

theorem Control.envelope (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) : Envelope S L P μ h := by
  rcases c with a|⟨a,b⟩
  · exact a.envelope l S r h
  exact b.envelope l a

theorem Control.select (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) :
    ∃ (ν : FiniteMeasure Heat) (φ : ℕ → ℕ), StrictMono φ ∧
      Plane S (L ∘ φ) (P ∘ φ) μ h (heatMoment ν) := by
  let A (n : ℕ) := entry (P n) (states S L n) μ h (L n)
  let E (n : ℕ) := shifted (states S L n) μ
  have p := l.eventually (eventually_gt_atTop 0)
  have a : ∀ᶠ n in atTop, ∀ i, 0 ≤ A n i :=
    p.mono fun _ y => amp_nn (prob_nn (S.heat _ _ y y) y)
  have e : ∀ᶠ n in atTop, ∀ i, 0 ≤ E n i :=
    p.mono fun _ y => energy_nn (S.heat _ _ y y) r.speed
  obtain ⟨u,v⟩ := c.inputs l r
  obtain ⟨C,k⟩ := c.envelope l r
  have id (n : ℕ) : pairTerms (P n) (states S L n) μ h (L n) 0 = A n := by
    funext i; simp [pairTerms,A,term]
  have j : ∀ᶠ n in atTop, Summable (A n) :=
    (u 0 le_rfl).mono fun n y => by rwa [id n] at y
  have b : ∀ᶠ n in atTop, (∑' i, A n i) ≤ C := by
    filter_upwards [k] with n hn
    rwa [corr,id n] at hn
  obtain ⟨ν,φ,i,hν⟩ := compact_series A E a e j b
  refine ⟨ν,φ,i,fun s hs => ?_⟩
  have w := (shrink (pref d) r.speed).comp (l.comp i.tendsto_atTop)
  have d₀ := ((hν s hs).mul (w.const_mul s).rexp).add ((v s hs).comp i.tendsto_atTop)
  simp only [mul_zero,exp_zero,mul_one,add_zero] at d₀
  have k' : ∀ᶠ n in atTop,
      (∑' j, frozen (A n) (E n) s j) ≤ corr S L P μ h n s ∧
      corr S L P μ h n s ≤ (∑' j, frozen (A n) (E n) s j) *
        exp (s*width (pref d) μ (L n)) + rejected S L P μ h d n s := by
    filter_upwards [a,e,p,j,u s hs,
      l.eventually (shift_cubes r.fast r.live r.uniform S r.speed)] with n an en pn jn un kn
    exact compare_series an en kn.2 hs (frozen_series an jn en hs).hasSum un.hasSum
      (discarded_sum (S.heat _ _ pn pn) pn un d)
  have q := i.tendsto_atTop.eventually k'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hν s hs) d₀
    (q.mono fun _ y => y.1) (q.mono fun _ y => y.2)

end Strip

end Exterior
end YMCS.Five
end
