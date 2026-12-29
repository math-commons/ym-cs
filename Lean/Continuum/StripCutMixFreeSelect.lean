import StripCutMixFreeEndpoint
import StripCutMixFreeClip
import StripCutMixOuter
/-! Extract a positive Laplace law without scalar gap assumptions. Negative energy differences are absorbed with an explicit error tending to zero. -/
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
namespace Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Table} {E : ℝ → Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}

def Controlled (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries) :=
  ∃ C : ℝ, ∀ n, Live (states S L n) (P n) C

lemma Controlled.sub {P : ℕ → MatrixEntries} (w : Controlled S L P) (φ : ℕ → ℕ) :
    Controlled S (L ∘ φ) (P ∘ φ) := by
  obtain ⟨C,h⟩ := w
  exact ⟨C,fun n => h (φ n)⟩

theorem Controlled.select {P : ℕ → MatrixEntries} (w : Controlled S L P)
    (l : Tendsto L atTop atTop) (m : 0 < μ) :
    ∃ (ν : FiniteMeasure Heat) (φ : ℕ → ℕ), StrictMono φ ∧
      Plane S (L ∘ φ) (P ∘ φ) μ 0 (heatMoment ν) := by
  obtain ⟨C,h⟩ := w
  let A := fun n => entry (P n) (states S L n) μ 0 (L n)
  let E := fun n => shifted (states S L n) μ
  have v := l.eventually (eventually_gt_atTop 0)
  have y : ∀ᶠ n in atTop, ∀ i, 0 ≤ A n i :=
    v.mono fun n p => amp_nn (prob_nn (S.heat _ _ p p) p)
  have d : ∀ᶠ n in atTop, Summable (A n) ∧ (∑' i, A n i) ≤ C :=
    v.mono fun n p => start_mass (S.heat _ _ p p) p m (h n).1.1
  obtain ⟨ν,φ,q,z⟩ := pair_compact A (fun n => cutGap (E n)) y
    (.of_forall fun _ _ => le_max_left _ _) (d.mono fun _ a => a.1) (d.mono fun _ a => a.2)
  refine ⟨ν,φ,q,fun s p => ?_⟩
  have j := ((tendsto_const_nhds (x := s)).div_atTop (l.comp q.tendsto_atTop)).mul_const C
  have c := (z s p).add j
  rw [zero_mul,add_zero] at c
  have i : ∀ᶠ n in atTop,
      let a := ∑' i, clipped (A n) (cutGap (E n)) s i
      a ≤ corr S L P μ 0 n s ∧ corr S L P μ 0 n s ≤ a + s/(L n)*C := by
    filter_upwards [v,y,d,l.eventually (eventually_ge_atTop s)] with n b e r g
    have k := end_mass (S.heat _ _ b b) b m (h n)
    exact clip_series e b p g r.1 k.1 k.2
  have b := q.tendsto_atTop.eventually i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (z s p) c
    (b.mono fun _ a => a.1) (b.mono fun _ a => a.2)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
