import StripCutMixDelay
/-! Each energy pair contributes one positive rank-one kernel with the sign of the level carried by the amplitudes. -/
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

open scoped ComplexConjugate ComplexOrder
variable {Q : ℕ → MatrixEntries} {k : ℤ}

def rankOne (w : ℝ) (p : ℕ → ℂ) : Table := fun i j => w * (conj (p i) * p j)

lemma rank_form (w : ℝ) (p : ℕ → ℂ) (D : Finset ℕ) (z : ℕ → ℂ) :
    form D z (rankOne w p) = ((w * ‖∑ i ∈ D, z i * p i‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul']
  simp only [form,rankOne,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma rank_pos {w : ℝ} (q : 0 ≤ w) (p : ℕ → ℂ) : positive (rankOne w p) := by
  intro D z
  rw [rank_form,Complex.zero_le_real]
  exact mul_nonneg q (sq_nonneg _)

def gapAt (X : ℕ → ℝ) (μ : ℝ) (a : ℕ × ℕ) :=
  shifted X μ a.2 - shifted X μ a.1

def wave (k : ℤ) (Q : ℕ → MatrixEntries) (a : ℕ × ℕ) (i : ℕ) :=
  orient k (Q i (a.2,a.1))

def mode (X : ℕ → ℝ) (Q : ℕ → MatrixEntries) (k : ℤ) (μ t b : ℝ) (a : ℕ × ℕ) :=
  rankOne (prob X t a.1 * exp (-b * gapAt X μ a)) (wave k Q a)

lemma mode_form (D : Finset ℕ) (z : ℕ → ℂ) (a : ℕ × ℕ) :
    form D z (mode X Q k μ t b a) =
      (pairTerms (mix D (orient k ∘ z) Q) X μ 0 t b a : ℂ) := by
  have h : (∑ i ∈ D, z i * wave k Q a i) =
      orient k (mix D (orient k ∘ z) Q (a.2,a.1)) := by
    simp only [mix,wave,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,
      map_mul,Function.comp_apply,orient_twice]
  rw [mode,rank_form,h,orient_norm]
  simp only [gapAt,pairTerms,term,entry,amplitude,mul_zero,zero_mul,exp_zero,mul_one]
  congr 1
  ring

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
