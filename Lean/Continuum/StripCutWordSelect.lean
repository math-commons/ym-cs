import StripCutWordEndpoints
/-! Uniform endpoint bounds allow compactness for all words of fixed physical width without any five-box estimate. -/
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

lemma Ends.sub {P : ℕ → MatrixEntries} (w : Ends S L P μ h) (a : StrictMono φ) :
    Ends S (L ∘ φ) (P ∘ φ) μ h := by
  obtain ⟨C,b⟩ := w
  exact ⟨C,a.tendsto_atTop.eventually b⟩

theorem Ends.select {P : ℕ → MatrixEntries} (w : Ends S L P μ h)
    (l : Tendsto L atTop atTop) :
    ∃ (ν : FiniteMeasure Heat) (φ : ℕ → ℕ), StrictMono φ ∧
      Plane S (L ∘ φ) (P ∘ φ) μ h (heatMoment ν) := by
  obtain ⟨C,w₀⟩ := w
  let A := fun n => entry (P n) (states S L n) μ h (L n)
  let E := fun n => shifted (states S L n) μ
  have v := l.eventually (eventually_gt_atTop 0)
  have y : ∀ᶠ n in atTop, ∀ i, 0 ≤ A n i :=
    v.mono fun n p => amp_nn (prob_nn (S.heat _ _ p p) p)
  have j₀ : Tendsto (fun n => L n-2*h) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    exact (l.eventually (eventually_ge_atTop (b+2*h))).mono fun _ a => le_sub_iff_add_le.mpr a
  have v₀ := j₀.eventually (eventually_gt_atTop 0)
  have d : ∀ᶠ n in atTop, Summable (A n) ∧ (∑' i, A n i) ≤ C := by
    filter_upwards [w₀,v₀] with i c p
    have y := c 0 ⟨le_rfl,p.le⟩
    have k : pairTerms (P i) (states S L i) μ h (L i) 0 = A i := by
      funext a; simp [A,pairTerms,term]
    rwa [corr,k] at y
  obtain ⟨ν,φ,q,z⟩ := pair_compact A (fun n => cutGap (E n)) y
    (.of_forall fun _ _ => le_max_left _ _) (d.mono fun _ a => a.1) (d.mono fun _ a => a.2)
  refine ⟨ν,φ,q,fun s p => ?_⟩
  have j := ((tendsto_const_nhds (x := s)).div_atTop (j₀.comp q.tendsto_atTop)).mul_const C
  have c := (z s p).add j
  rw [zero_mul,add_zero] at c
  have i : ∀ᶠ n in atTop,
      let a := ∑' i, clipped (A n) (cutGap (E n)) s i
      a ≤ corr S L P μ h n s ∧ corr S L P μ h n s ≤ a + s/(L n-2*h)*C := by
    filter_upwards [v₀,y,d,j₀.eventually (eventually_ge_atTop s),w₀] with n b e r g f
    have k := f (L n-2*h) ⟨b.le,le_rfl⟩
    exact clip_series e b p g r.1 k.1 k.2
  have b := q.tendsto_atTop.eventually i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (z s p) c
    (b.mono fun _ a => a.1) (b.mono fun _ a => a.2)


end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
