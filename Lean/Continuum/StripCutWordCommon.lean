import StripCutWordSelect
/-! One volume subsequence handles all cross terms. Each resulting finite quadratic form has a positive Laplace law. -/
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

theorem select_ends {μ : ℝ} {L : ℕ → ℝ} {S : Spectrum F}
    {h : ℝ} (l : Tendsto L atTop atTop)
    (P : ℕ → ℕ → MatrixEntries)
    (c : ∀ i, Ends S L (P i) μ h) :
    ∃ (φ : ℕ → ℕ) (ν : ℕ → FiniteMeasure Heat), StrictMono φ ∧
      ∀ i, Plane S (L ∘ φ) (P i ∘ φ) μ h (heatMoment (ν i)) := by
  let q := fun i (φ : ℕ → ℕ) =>
    ∃ ν : FiniteMeasure Heat, Plane S (L ∘ φ) (P i ∘ φ) μ h (heatMoment ν)
  have b (i : ℕ) (φ : Pick) : ∃ ψ : Pick, q i (φ.val ∘ ψ.val) := by
    obtain ⟨ν,ψ,k,a⟩ := ((c i).sub φ.property).select (l.comp φ.property.tendsto_atTop)
    exact ⟨⟨ψ,k⟩,ν,a⟩
  obtain ⟨φ,k,v⟩ := refine_all q b
  have w (i : ℕ) : ∃ ν : FiniteMeasure Heat,
      Plane S (L ∘ φ) (P i ∘ φ) μ h (heatMoment ν) := by
    obtain ⟨ψ,⟨ν,a⟩,e⟩ := v i
    exact ⟨ν,fun s p => e.keep (fun n => corr S L (P i) μ h n s) (a s p)⟩
  choose ν y using w
  exact ⟨φ,ν,k,y⟩



theorem WordSeries.free_outer (w : WordSeries S L k μ h P Z) (l : Tendsto L atTop atTop)
    (a : UnitDiagonal Z L h) (m : 0 < μ) :
    ∃ φ E, StrictMono φ ∧ Outer Z φ E := by
  obtain ⟨φ,ν,s,c⟩ := select_ends l (fun n => direction k P (tests n) (vector n))
    (fun n => w.ends a l m _ _)
  refine ⟨φ,fun b => decode (fun n => (heatMoment (ν n) b : ℂ)),s,?_⟩
  intro b v
  exact decode_limit (B := fun n => Z (φ n) b) (fun n =>
    w.transfer l s (tests n) (vector n) v (c n b v.le))

theorem WordSeries.free_spectral (w : WordSeries S L k μ h P Z) (o : Outer Z φ E)
    (l : Tendsto L atTop atTop) (s : StrictMono φ) (a : UnitDiagonal Z L h) (m : 0 < μ) :
    Spectral E 0 := by
  intro D z
  obtain ⟨ν,ψ,u,c⟩ := ((w.ends a l m D z).sub s).select (l.comp s.tendsto_atTop)
  refine ⟨Strip.spectral ν,(spectral_laplace ν).positive,by simp,?_⟩
  intro b v
  have y := (form_limit D z (o b v)).comp u.tendsto_atTop
  have t := c b v.le
  rw [positive_time ν v] at t
  exact tendsto_nhds_unique y (w.transfer l (s.comp u) D z v t)


end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
