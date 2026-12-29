import StripCutWordSample
/-! The common scalar hypothesis controls the complete family of positive-width words after the free separation is fixed. -/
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

lemma WordSeries.columns (w : WordSeries S L k μ h P Z) (D : Finset ℕ) (z : ℕ → ℂ) :
    Control S L (direction k P D z) μ h :=
  Or.inl ⟨Mixed.cost D (orient k ∘ z),.of_forall fun i => mix_bound _ _ (fun j => (w.bound i j).1.1)⟩

lemma WordSeries.transfer (w : WordSeries S L k μ h P Z) (l : Tendsto L atTop atTop)
    (s : StrictMono φ) (D : Finset ℕ) (z : ℕ → ℂ) (v : 0 < b)
    (c : Tendsto (fun n => corr S (L ∘ φ) (direction k P D z ∘ φ) μ h n b) atTop (𝓝 a)) :
    Tendsto (fun n => form D z (Z (φ n) b)) atTop (𝓝 (a : ℂ)) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp c).congr' ?_
  filter_upwards [(l.comp s.tendsto_atTop).eventually (eventually_gt_atTop (b+2*h))] with n a₀
  change b+2*h < L (φ n) at a₀
  exact (w.formula (φ n) b v (by linarith) D z).symm

theorem WordSeries.outer (w : WordSeries S L k μ h P Z) (l : Tendsto L atTop atTop)
    (f : Common F μ) :
    ∃ φ E, StrictMono φ ∧ Outer Z φ E := by
  obtain ⟨φ,ν,s,c⟩ := f S L (fun n => direction k P (tests n) (vector n))
    (fun _ => h) l (fun n => w.columns _ _)
  refine ⟨φ,fun b => decode (fun n => (transform (spectral (ν n)) b : ℂ)),s,?_⟩
  intro b v
  exact decode_limit (B := fun n => Z (φ n) b) (fun n =>
    w.transfer l s (tests n) (vector n) v ((c n).represented b v))

theorem WordSeries.spectral (w : WordSeries S L k μ h P Z) (o : Outer Z φ E)
    (l : Tendsto L atTop atTop) (s : StrictMono φ) (f : Common F μ) :
    Spectral E μ := by
  intro D z
  obtain ⟨ψ,ν,u,c⟩ := f S (L ∘ φ) (fun _ => direction k P D z ∘ φ) (fun _ => h)
    (l.comp s.tendsto_atTop) (fun _ => (w.columns D z).subsequence s)
  refine ⟨Strip.spectral (ν 0),(c 0).support,(c 0).excluded,?_⟩
  intro b v
  have a := (form_limit D z (o b v)).comp u.tendsto_atTop
  exact tendsto_nhds_unique a (w.transfer l (s.comp u) D z v ((c 0).represented b v))


end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
