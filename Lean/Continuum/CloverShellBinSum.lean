import CloverShellBinIntegral
/-! The series of tail costs is independent of the mesh and the measured sites. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {F H : Field N → ℂ} {s α A : ℝ} {m : ℕ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
variable {P : ℝ}

def costTerm (n j : ℕ) := (j:ℝ)^n * Real.exp (-(1/512) * (j:ℝ))
def costSum (n : ℕ) := ∑' j, costTerm n j

lemma term_nn (n j : ℕ) : 0 ≤ costTerm n j := by unfold costTerm; positivity

lemma series_le (n m : ℕ) : ∑ j ∈ range m, costTerm n j ≤ costSum n := by
  have h : Summable (costTerm n) :=
    Real.summable_pow_mul_exp_neg_nat_mul n (show (0:ℝ) < 1/512 by norm_num)
  exact h.sum_le_tsum _ (fun j _ => term_nn n j)

lemma level_bound (g : 0 < β) (h : FaceControl N β k P) (x : Fin n → Site N) (j : ℕ) :
    (j:ℝ)^n * variationOf β k (hits x (stepSize β j)) ≤
      12*n*Real.exp P * costTerm n j := by
  refine (mul_le_mul_of_nonneg_left (hits_bound h x (stepSize β j))
    (pow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_
  rw [show P - β * stepSize β j / 128 = P + -(1/512)*(j:ℝ) by
    unfold stepSize; field_simp; ring, Real.exp_add, costTerm]
  ring

theorem bins_bound (g : 0 < β) (h : FaceControl N β k P) (x : Fin n → Site N) :
    variationOf β k (bins β x) ≤ ratio N β k + 12*n*Real.exp P * costSum n := by
  rw [bins_eq]
  refine add_le_add (total_variation g.le k N) ((sum_le_sum fun j _ =>
    level_bound g h x j).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (series_le n _) (by positivity)

end YMCS.Marked.Shell
end
