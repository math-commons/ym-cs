import StripCutMixVacuum
/-! The zero-energy-subtracted matrix contracts in positive semidefinite order for arbitrary nonnegative real shifts. -/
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

def remainder (E : ℝ → Table) (V : Table) (b : ℝ) : Table := E b - V

def slack (E : ℝ → Table) (V : Table) (μ b s : ℝ) : Table :=
  (exp (-s*(μ/2)) : ℂ) • remainder E V b - remainder E V (b+s)

lemma sub_form (A B : Table) (D : Finset ℕ) (z : ℕ → ℂ) :
    form D z (A-B) = form D z A - form D z B := by
  simp only [form,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma scale_form (A : Table) (a : ℂ) (D : Finset ℕ) (z : ℕ → ℂ) :
    form D z (a • A) = a * form D z A := by
  simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

structure MatrixGap (E : ℝ → Table) (V : Table) (μ : ℝ) : Prop where
  vacuum : AtInfinity E V
  ground : (Matrix.of V).PosSemidef
  excited : ∀ b : ℝ, 0 < b → (Matrix.of (remainder E V b)).PosSemidef
  decay : ∀ b s : ℝ, 0 < b → 0 ≤ s → (Matrix.of (slack E V μ b s)).PosSemidef

theorem Spectral.matrix_gap (p : Spectral E μ) : ∃ V, MatrixGap E V μ := by
  obtain ⟨V,h,q⟩ := p.vacuum
  refine ⟨V,h,q.gram,fun b v => positive.gram ?_,fun b s v a => positive.gram ?_⟩
  · intro D z
    obtain ⟨ρ,r⟩ := p D z
    rw [remainder,sub_form,r.value _ v,r.atom h,← Complex.ofReal_sub,Complex.zero_le_real]
    exact sub_nonneg.mpr (vacuum_below r.laplace v.le)
  intro D z
  obtain ⟨ρ,r⟩ := p D z
  rw [slack,sub_form,scale_form,remainder,remainder,sub_form,sub_form,
    r.value _ v,r.value _ (add_pos_of_pos_of_nonneg v a),r.atom h,
    ← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,Complex.zero_le_real]
  exact sub_nonneg.mpr (decay_real r.laplace r.gap v.le a)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
