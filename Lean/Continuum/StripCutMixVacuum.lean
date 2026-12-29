import StripCutMixDecay
import StripDiscrete
/-! One positive zero-energy matrix for all directions. A spectral atom is permitted, with no assumption about vacuum multiplicity. -/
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

def AtInfinity (E : ℝ → Table) (V : Table) :=
  ∀ i j, Tendsto (fun b => E b i j) atTop (𝓝 (V i j))

lemma infinity_form (p : AtInfinity E V) (D : Finset ℕ) (z : ℕ → ℂ) :
    Tendsto (fun b => form D z (E b)) atTop (𝓝 (form D z V)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (p i j).const_mul _

lemma RepresentsForm.infty {D : Finset ℕ} {z : ℕ → ℂ} (p : RepresentsForm E μ D z ρ) :
    Tendsto (fun b => form D z (E b)) atTop (𝓝 ((ρ : Measure ℝ).real {0} : ℂ)) :=
  (Complex.continuous_ofReal.continuousAt.tendsto.comp p.laplace.vacuum).congr'
    ((eventually_gt_atTop 0).mono fun b h => (p.value b h).symm)

theorem Spectral.vacuum (p : Spectral E μ) : ∃ V, AtInfinity E V ∧ positive V := by
  choose ρ h using p
  let f := fun D z => ((ρ D z) : Measure ℝ).real {0}
  have v : AtInfinity E (recover f) := by
    intro i j
    let u := fun a => (h {i,j} (plus i j a)).infty
    have l := (((u 1).sub (u (-1))).sub
      (((u Complex.I).sub (u (-Complex.I))).const_mul Complex.I)).div_const 4
    exact l.congr' (.of_forall fun b => polar (E b) i j)
  refine ⟨_,v,?_⟩
  intro D z
  rw [tendsto_nhds_unique (infinity_form v D z) (h D z).infty,Complex.zero_le_real]
  exact measureReal_nonneg

lemma RepresentsForm.atom {D : Finset ℕ} {z : ℕ → ℂ}
    (p : RepresentsForm E μ D z ρ) (v : AtInfinity E V) :
    form D z V = ((ρ : Measure ℝ).real {0} : ℂ) :=
  tendsto_nhds_unique (infinity_form v D z) p.infty

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
