import WardParts
import Mathlib.Analysis.Normed.Group.Tannery

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

open Filter
open scoped Topology
variable {X J : Type*} (F : Series X) (A : X → Series J) {d : ℕ}

def scaled (d : ℕ) (s : ℝ) (m : X →₀ ℕ) : Series J :=
  if d ≤ (slots m).card then (s^((slots m).card-d)) • block F A m else 0

def rest (d : ℕ) (s : ℝ) := ∑' m, scaled F A d s m

lemma exact_zero (d : ℕ) (m : X →₀ ℕ) :
    scaled F A d 0 m = homogeneous F A d m := by
  unfold scaled homogeneous
  split_ifs with h e e
  · simp [e]
  · simp [zero_pow (by omega : (slots m).card-d ≠ 0)]
  · omega
  · rfl

lemma scaled_zero (d : ℕ) : rest F A d 0 = jet F A d := by
  simp only [rest,exact_zero,jet]

lemma block_scale (s : ℝ) (m : X →₀ ℕ) :
    block F (s • A) m = s^(slots m).card • block F A m := by
  simp only [block,Pi.smul_apply,← Finset.smul_prod,mul_smul_comm]

lemma jet_scale [Fintype X] (s : ℝ) (d : ℕ) : jet F (s • A) d = s^d • jet F A d := by
  refine (finite F _ d).unique (((finite F A d).const_smul (s^d)).congr_fun ?_)
  intro m
  simp only [homogeneous,block_scale]
  split
  · next h => rw [h]
  · rw [smul_zero]

lemma bound [Fintype X] {s B : ℝ} (h : ‖A‖ ≤ B) (hs : |s| * B ≤ 1) (m : X →₀ ℕ) :
    ‖scaled F A d s m‖ ≤ ‖entry m F‖ * B^d := by
  have hb := (norm_nonneg _).trans h
  rw [scaled]
  split
  · next hd =>
    rw [norm_smul,Real.norm_eq_abs,abs_pow]
    have e : ‖block F A m‖ ≤ ‖entry m F‖ * B ^ (slots m).card := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_atom]
      exact mul_le_mul_of_nonneg_left
        ((Finset.norm_prod_le _ _).trans ((prod_le_prod (fun i _ => norm_nonneg _)
          (fun i _ => (norm_le_pi_norm A i.1).trans h)).trans_eq (prod_const _))) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
    rw [show B ^ (slots m).card = B^((slots m).card-d) * B^d by
      rw [← pow_add,Nat.sub_add_cancel hd]]
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (n := (slots m).card-d) (by positivity) hs))
    rw [mul_pow]
    ring
  · rw [norm_zero]; positivity

end
end YMCS.Ward
