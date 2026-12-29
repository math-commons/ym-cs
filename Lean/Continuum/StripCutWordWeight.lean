import StripCutWordActual
import StripCutMixResult
/-! Removing the two occupied intervals from the free time gives an exact ratio of thermal sums. This multiplier need not be uniformly bounded. -/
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

def factor (X : ℕ → ℝ) (t h : ℝ) :=
  mass (thermal X (t-2*h)) / mass (thermal X t)

lemma factor_pos (u : HeatList f X) (l : 0 < t) (a : 0 < t-2*h) :
    0 < factor X t h :=
  div_pos (one_pos.trans_le (mass_one (thermal_list u a)))
    (one_pos.trans_le (mass_one (thermal_list u l)))

lemma shift_prob (u : HeatList f X) (l : 0 < t) (a : 0 < t-2*h) (μ : ℝ) (j : ℕ) :
    prob X t j * exp (2*h*shifted X μ j) = factor X t h * prob X (t-2*h) j := by
  have v := one_pos.trans_le (mass_one (thermal_list u a))
  rcases (u.1 j).eq_or_lt with e|e
  · simp [prob,thermal,← e,Real.zero_rpow l.ne',Real.zero_rpow a.ne']
  rw [prob_shift u e μ,prob_shift u e μ,div_mul_eq_mul_div,← exp_add,
    show -t*shifted X μ j + 2*h*shifted X μ j = -(t-2*h)*shifted X μ j by ring,factor]
  rw [div_mul_div_comm,mul_comm (mass _),mul_div_mul_right _ _ v.ne']

theorem factor_pair (u : HeatList f X) (l : 0 < t) (a : 0 < t-2*h)
    (P : MatrixEntries) (μ b : ℝ) (i : ℕ × ℕ) :
    pairTerms P X μ h t b i = factor X t h * pairTerms P X μ 0 (t-2*h) b i := by
  simp only [pairTerms,term,entry,amplitude,mul_zero,zero_mul,exp_zero,mul_one,shift_prob u l a]
  ring

theorem factor_value (u : HeatList f X) (l : 0 < t) (a : 0 < t-2*h)
    (Q : ℕ → MatrixEntries) (k : ℤ) (μ b : ℝ) (D : Finset ℕ) (z : ℕ → ℂ) :
    pairValue X Q k μ h t b D z = factor X t h * value X Q k μ (t-2*h) b D z := by
  rw [pairValue,value,← tsum_mul_left]
  exact tsum_congr (factor_pair u l a _ _ _)

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
