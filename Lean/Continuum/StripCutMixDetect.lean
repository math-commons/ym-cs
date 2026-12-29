import StripCutMixResult
/-! A positive table vanishes when its diagonal vanishes. Any nonconstant time dependence forces a strictly positive diagonal difference at every two-to-one pair of times. -/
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

lemma positive.zero (v : positive V) (h : ∀ j, V j j = 0) : V = 0 := by
  funext i j
  have a (z : ℂ) : form {i,j} (plus i j z) V = 0 := by
    have b : form {i,j} (plus i j (-z)) V = -form {i,j} (plus i j z) V := by
      simp only [form_plus,h,map_neg]
      ring
    exact le_antisymm (neg_nonneg.mp (b ▸ v {i,j} (plus i j (-z)))) (v _ _)
  have r := polar V i j
  simp only [a,extract,sub_self,mul_zero,zero_div] at r
  exact r.symm

lemma time_comparison (p : Spectral E μ) (v : 0 < b) :
    positive (E b - E (2*b)) := by
  intro D z
  obtain ⟨ρ,u⟩ := p D z
  rw [sub_form,u.value _ v,u.value _ (by positivity),← Complex.ofReal_sub,Complex.zero_le_real]
  refine sub_nonneg.mpr (integral_mono_ae (u.laplace.finite (by positivity))
    (u.laplace.finite v.le) ?_)
  filter_upwards [u.support] with x h
  exact exp_le_exp.mpr (by nlinarith)

lemma constant_of_null {ρ : FiniteMeasure ℝ} (p : ∀ᵐ x ∂(ρ : Measure ℝ), 0 ≤ x)
    (e : (ρ : Measure ℝ) (Set.Ioi 0) = 0) (b s : ℝ) : transform ρ b = transform ρ s := by
  have h : ∀ᵐ x ∂(ρ : Measure ℝ), x ∉ Set.Ioi (0:ℝ) := compl_mem_ae_iff.mpr e
  refine integral_congr_ae ?_
  filter_upwards [p,h] with x a c
  simp [show x = 0 from le_antisymm (le_of_not_gt c) a]

def Dynamic (E : ℝ → Table) := ∃ b s : ℝ, 0 < b ∧ 0 < s ∧ E b ≠ E s

lemma Spectral.detect (p : Spectral E μ) (v : 0 < b) (e : Dynamic E) :
    ∃ j, (E (2*b) j j).re < (E b j j).re := by
  by_contra! h
  have d : E b - E (2*b) = 0 := by
    refine (time_comparison p v).zero (fun i => ?_)
    have q := time_comparison p v {i} (fun _ => 1)
    simp [form] at q
    exact sub_eq_zero.mpr (Complex.ext (le_antisymm (h i) q.1) q.2.symm)
  obtain ⟨s,t,a,l,w⟩ := e
  refine w (form_ext fun D z => ?_)
  obtain ⟨ρ,u⟩ := p D z
  rw [u.value _ a,u.value _ l]
  rcases eq_or_ne ((ρ : Measure ℝ) (Set.Ioi 0)) 0 with k|k
  · rw [constant_of_null u.support k s t]
  have j := u.laplace.strict v (pos_iff_ne_zero.mpr k)
  have r := u.value _ v
  rw [sub_eq_zero.mp d,u.value _ (by positivity),Complex.ofReal_inj] at r
  exact (j.ne r).elim

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
