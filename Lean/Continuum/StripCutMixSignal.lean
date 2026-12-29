import StripCutMixDetect
/-! Test time dependence in the entire mixed matrix by a single original diagonal lattice signal. -/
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

def drop (Z : Table) (Y : Table) (i : ℕ) := (Z i i).re - (Y i i).re

variable {i : ℕ}

lemma Iteration.inner_drop (w : Iteration g k U μ σ φ Z E) (j i : ℕ)
    (p : 0 < b) (h : 2*b < L i) :
    Tendsto (fun n => differenceAt g k U j b i (σ i n)) atTop
      (𝓝 (drop (Z i b) (Z i (2*b)) j)) :=
  (Complex.continuous_re.continuousAt.tendsto.comp (w.inner i b p (by linarith) j j)).sub
    (Complex.continuous_re.continuousAt.tendsto.comp (w.inner i _ (by positivity) h j j))

lemma Iteration.outer_drop (w : Iteration g k U μ σ φ Z E) (j : ℕ)
    (p : 0 < b) :
    Tendsto (fun i => drop (Z (φ i) b) (Z (φ i) (2*b)) j) atTop
      (𝓝 (drop (E b) (E (2*b)) j)) :=
  (Complex.continuous_re.continuousAt.tendsto.comp (w.outer b p j j)).sub
    (Complex.continuous_re.continuousAt.tendsto.comp (w.outer (2*b) (by positivity) j j))

theorem Iteration.dynamic_iff (w : Iteration g k U μ σ φ Z E)
    (l : Tendsto L atTop atTop) (p : 0 < b) :
    Dynamic E ↔ ∃ j, ∃ δ > 0, persistsAt g k U σ φ j b δ := by
  have a := (l.comp w.volume.tendsto_atTop).eventually (eventually_gt_atTop (2*b))
  constructor
  · intro d
    obtain ⟨j,h⟩ := w.spectral.detect p d
    have y : 0 < drop (E b) (E (2*b)) j := sub_pos.mpr h
    refine ⟨j,_,half_pos y,?_⟩
    filter_upwards [(w.outer_drop j p).eventually (lt_mem_nhds (half_lt_self y)),a] with i k q
    exact ((w.inner_drop j (φ i) p q).eventually (lt_mem_nhds k)).mono fun _ m => m.le
  rintro ⟨j,δ,v,q⟩
  have h : δ ≤ drop (E b) (E (2*b)) j := by
    refine ge_of_tendsto (w.outer_drop j p) ?_
    filter_upwards [a,q] with i c d
    exact ge_of_tendsto (w.inner_drop j (φ i) p c) d
  refine ⟨b,2*b,p,by positivity,fun r => ?_⟩
  simp only [r,drop,sub_self] at h
  exact v.not_ge h

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
