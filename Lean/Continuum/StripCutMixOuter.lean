import StripCutMixPhases
/-! One volume subsequence suffices. It is chosen using only the countable family needed by polarization. -/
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

lemma Expansion.columns (w : Expansion S L k μ P Z) (D : Finset ℕ) (z : ℕ → ℂ) :
    Control S L (direction k P D z) μ 0 :=
  Or.inl ⟨cost D (orient k ∘ z),.of_forall fun i => mix_bound _ _ (w.bound i)⟩

lemma Expansion.transfer (w : Expansion S L k μ P Z) (l : Tendsto L atTop atTop)
    (s : StrictMono φ) (D : Finset ℕ) (z : ℕ → ℂ) (v : 0 < b)
    (c : Tendsto (fun n => corr S (L ∘ φ) (direction k P D z ∘ φ) μ 0 n b) atTop (𝓝 a)) :
    Tendsto (fun n => form D z (Z (φ n) b)) atTop (𝓝 (a : ℂ)) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp c).congr' ?_
  filter_upwards [(l.comp s.tendsto_atTop).eventually (eventually_gt_atTop b)] with n h
  exact (w.formula (φ n) b v h D z).symm

theorem Expansion.outer (w : Expansion S L k μ P Z) (l : Tendsto L atTop atTop)
    (f : Common F μ) :
    ∃ φ E, StrictMono φ ∧ Outer Z φ E := by
  obtain ⟨φ,ν,s,c⟩ := f S L (fun n => direction k P (tests n) (vector n))
    (fun _ => 0) l (fun n => w.columns _ _)
  refine ⟨φ,fun b => decode (fun n => (transform (spectral (ν n)) b : ℂ)),s,?_⟩
  intro b v
  exact decode_limit (B := fun n => Z (φ n) b) (fun n =>
    w.transfer l s (tests n) (vector n) v ((c n).represented b v))

theorem Outer.positive (o : Outer Z φ E) (w : Expansion S L k μ P Z)
    (l : Tendsto L atTop atTop) (s : StrictMono φ) (p : 0 < b) : Mixed.positive (E b) :=
  Mixed.positive.closed (((l.comp s.tendsto_atTop).eventually (eventually_gt_atTop b)).mono
    fun n t => w.gram (φ n) b p t) (o b p)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
