import StripCutMixLatticeStep
/-! Consecutive drops are moments of a positive measure. A violation of any fixed positive ratio bound propagates to every later index. -/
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

def weight (n : ℕ) (x : ℝ) :=
  exp (-((n:ℝ)+1)*x) - exp (-(((n+1:ℕ):ℝ)+1)*x)

lemma weight_pos (n : ℕ) (x : ℝ) (h : 0 ≤ x) : 0 ≤ weight n x := by
  apply sub_nonneg.mpr
  apply exp_le_exp.mpr
  push_cast
  linarith

lemma weight_succ (n : ℕ) (x : ℝ) : weight (n+1) x = exp (-x) * weight n x := by
  rw [weight,weight,mul_sub,← exp_add,← exp_add]
  push_cast
  congr 2 <;> ring

lemma weights {i : ℕ} (q : RepresentsForm E μ {i} (fun _ => 1) ρ) (n : ℕ) :
    Integrable (weight n) (ρ : Measure ℝ) ∧ step E i n = ∫ x, weight n x ∂(ρ : Measure ℝ) := by
  have l (n : ℕ) := q.laplace.finite (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)
  have a (n : ℕ) : (E ((n:ℝ)+1) i i).re = transform ρ ((n:ℝ)+1) := by
    simpa [form] using congrArg Complex.re (q.value ((n:ℝ)+1) (by positivity))
  refine ⟨(l n).sub (l (n+1)),?_⟩
  rw [step,a,a,transform,transform,← integral_sub (l n) (l (n+1))]
  rfl

lemma Spectral.propagate (p : Spectral E μ) (i n : ℕ) (q : ℝ) :
    q * (step E i (n+1) - q * step E i n) ≤ step E i (n+2) - q * step E i (n+1) := by
  obtain ⟨ρ,u⟩ := p {i} (fun _ => 1)
  have a := weights u
  rw [(a n).2,(a (n+1)).2,(a (n+2)).2,← integral_const_mul,← integral_const_mul,
    ← integral_sub (a (n+1)).1 ((a n).1.const_mul q),
    ← integral_sub (a (n+2)).1 ((a (n+1)).1.const_mul q),← integral_const_mul]
  refine integral_mono_ae (((a (n+1)).1.sub ((a n).1.const_mul q)).const_mul q)
    ((a (n+2)).1.sub ((a (n+1)).1.const_mul q)) ?_
  filter_upwards [u.support] with x h
  rw [weight_succ (n+1),weight_succ n]
  nlinarith only [mul_nonneg (sq_nonneg (exp (-x)-q)) (weight_pos n x h)]

lemma Spectral.ratio (p : Spectral E μ) (i n : ℕ) :
    step E i (n+1) ≤ exp (-(μ/2)) * step E i n := by
  obtain ⟨ρ,u⟩ := p {i} (fun _ => 1)
  have h : ∀ᵐ x ∂(ρ : Measure ℝ), x ∉ Set.Ioo (0:ℝ) (μ/2) := compl_mem_ae_iff.mpr u.gap
  rw [(weights u n).2,(weights u (n+1)).2,← integral_const_mul]
  refine integral_mono_ae (weights u (n+1)).1 ((weights u n).1.const_mul _) ?_
  filter_upwards [u.support,h] with x a l
  rw [weight_succ]
  rcases a.eq_or_lt with b|b
  · simp [← b,weight]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg
    (le_of_not_gt fun k => l ⟨b,k⟩))) (weight_pos n x a)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
