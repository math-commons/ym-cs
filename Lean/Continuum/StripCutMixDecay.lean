import StripCutMixLawPlane
/-! A sharp shift estimate after subtracting the mass at energy zero, valid at every real positive time. -/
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

lemma decay_real (u : Laplace (ρ : Measure ℝ) (transform ρ))
    (g : (ρ : Measure ℝ) (Set.Ioo 0 (μ/2)) = 0)
    (v : 0 ≤ b) (p : 0 ≤ s) :
    transform ρ (b+s) - (ρ : Measure ℝ).real {0} ≤
      exp (-s*(μ/2)) * (transform ρ b - (ρ : Measure ℝ).real {0}) := by
  let I := ({0} : Set ℝ).indicator (fun _ => (1:ℝ))
  have j : Integrable I (ρ : Measure ℝ) :=
    (integrable_const _).indicator (measurableSet_singleton _)
  have a : (ρ : Measure ℝ).real {0} = ∫ x, I x ∂(ρ : Measure ℝ) := by
    rw [integral_indicator_const _ (measurableSet_singleton _),smul_eq_mul,mul_one]
  have h : ∀ᵐ x ∂(ρ : Measure ℝ), x ∉ Set.Ioo (0:ℝ) (μ/2) := compl_mem_ae_iff.mpr g
  rw [a,u.rep _ (add_nonneg v p),u.rep _ v,← integral_sub (u.finite (add_nonneg v p)) j,
    ← integral_sub (u.finite v) j,← integral_const_mul]
  refine integral_mono_ae ((u.finite (add_nonneg v p)).sub j)
    (((u.finite v).sub j).const_mul _) ?_
  filter_upwards [u.positive,h] with x e q
  rcases e.eq_or_lt with a|a
  · subst x; simp [I]
  have l : μ/2 ≤ x := le_of_not_gt fun b => q ⟨a,b⟩
  simp only [I,Set.indicator_of_notMem (show x ∉ ({0}:Set ℝ) from a.ne'),
    sub_zero,← exp_add]
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left l p]

lemma vacuum_below (u : Laplace (ρ : Measure ℝ) (transform ρ)) (v : 0 ≤ b) :
    (ρ : Measure ℝ).real {0} ≤ transform ρ b :=
  sub_nonneg.mp ((mul_nonneg measureReal_nonneg (exp_pos _).le).trans (u.lower v 1))

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
