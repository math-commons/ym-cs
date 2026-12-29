import StripCutMixDominate
import StripCutMixSamples
/-! Exponential upper bounds for the individual diagonal remainders force exclusion for every finite complex combination. -/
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

lemma no_slice_const {ν : Measure ℝ} [IsFiniteMeasure ν] {m : ℝ} (w : Laplace ν f)
    (v : ∀ n : ℕ, f (n+1) - ν.real {0} ≤ exp (-(n:ℝ)*m)*C) (j : a < m) :
    ν (Set.Ioc 0 a) = 0 := by
  have q := (((exp_vanish (sub_pos.mpr j)).comp tendsto_natCast_atTop_atTop).mul_const C)
  rw [zero_mul] at q
  apply (measureReal_eq_zero_iff (measure_ne_top ν _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_mul_le_mul_right _ (exp_pos (-a))
  rw [zero_mul]
  refine ge_of_tendsto q ?_
  filter_upwards with n
  have r := v n
  apply le_of_mul_le_mul_right _ (exp_pos (-(n:ℝ)*a))
  rw [mul_assoc,← exp_add,show -a + -(n:ℝ)*a = -((n:ℝ)+1)*a by ring]
  refine ((w.lower (by positivity) a).trans r).trans_eq ?_
  simp only [Function.comp_apply]
  rw [mul_right_comm,← exp_add,show -(n:ℝ)*(m-a) + -(n:ℝ)*a = -(n:ℝ)*m by ring]


theorem diagonal_gap {m : ℝ} (p : Spectral E μ) (h : AtInfinity E V)
    (d : ∀ i, ∃ C : ℝ, ∀ n : ℕ, (remainder E V (n+1) i i).re ≤ exp (-(n:ℝ)*m)*C) :
    Spectral E (2*m) := by
  choose C e using d
  intro D z
  obtain ⟨ρ,q⟩ := p D z
  refine ⟨ρ,q.support,?_,q.value⟩
  have v (n : ℕ) : transform ρ (n+1) - (ρ : Measure ℝ).real {0} ≤
      exp (-(n:ℝ)*m)*((D.card:ℝ)*∑ i ∈ D, ‖z i‖^2*C i) := by
    have y : positive (remainder E V (n+1)) := by
      intro A w
      obtain ⟨ν,t⟩ := p A w
      rw [remainder,sub_form,t.value _ (by positivity),t.atom h,← Complex.ofReal_sub,Complex.zero_le_real]
      exact sub_nonneg.mpr (vacuum_below t.laplace (by positivity))
    have j := y.dominate D z
    rw [remainder,sub_form,q.value _ (by positivity),q.atom h,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_re] at j
    refine j.trans ?_
    rw [mul_left_comm,Finset.mul_sum D _ (exp (-(n:ℝ)*m))]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    rw [mul_left_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (e i n) (sq_nonneg _)
  rw [show 2*m/2 = m by ring]
  have u (n : ℕ) := no_slice_const q.laplace v (show m-1/(n+1:ℝ) < m by
    exact sub_lt_self _ (by positivity))
  refine measure_mono_null (t := ⋃ n : ℕ, Set.Ioc (0:ℝ) (m-1/(n+1:ℝ))) ?_
    (measure_iUnion_null u)
  intro x hx
  obtain ⟨n,e⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
  exact Set.mem_iUnion.mpr ⟨n,hx.1,by linarith⟩

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
