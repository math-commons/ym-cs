import StripCutMixFreePlane
/-! An exact integer-time criterion on a selected limit. This route does not assume a finite-volume trace gap. -/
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

def Samples (E : ℝ → Table) (m : ℝ) :=
  ∀ n j : ℕ, positive ((exp (-(n:ℝ)*m) : ℂ) • E 1 - (E (n+1) - E (j+1)))

theorem Spectral.samples (p : Spectral E μ) : Samples E (μ/2) := by
  intro n j D z
  obtain ⟨ρ,q⟩ := p D z
  have v := q.laplace.samples q.gap n j
  rw [sub_form,scale_form,sub_form,q.value _ one_pos,q.value _ (by positivity),
    q.value _ (by positivity),← Complex.ofReal_mul,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,Complex.zero_le_real]
  exact sub_nonneg.mpr v

theorem Spectral.upgrade {m : ℝ} (p : Spectral E μ) (a : Samples E m) :
    Spectral E (2*m) := by
  intro D z
  obtain ⟨ρ,q⟩ := p D z
  refine ⟨ρ,q.support,?_,q.value⟩
  rw [show 2*m/2 = m by ring,← q.laplace.samples_iff]
  intro n j
  have v := a n j D z
  rw [sub_form,scale_form,sub_form,q.value _ one_pos,q.value _ (by positivity),
    q.value _ (by positivity),← Complex.ofReal_mul,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,Complex.zero_le_real] at v
  exact sub_nonneg.mp v

theorem Spectral.gap_iff {m : ℝ} (p : Spectral E μ) :
    Spectral E (2*m) ↔ Samples E m := by
  refine ⟨fun h => ?_,p.upgrade⟩
  simpa only [show 2*m/2 = m by ring] using h.samples

theorem Iteration.upgrade {m : ℝ} (w : Iteration g k U 0 σ φ Z E)
    (a : Samples E m) :
    Iteration g k U (2*m) σ φ Z E ∧ ∃ V, MatrixGap E V (2*m) := by
  have p := w.spectral.upgrade a
  exact ⟨⟨w.mesh,w.volume,w.inner,w.outer,w.gram,p⟩,p.matrix_gap⟩

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
