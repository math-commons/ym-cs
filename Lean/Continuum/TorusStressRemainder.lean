import TorusStressRealize
/-! Bounds on the remainder after deleting a fixed number of ordered entries. They hold also for infinite lists. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {A Z : ι → ℕ → ℝ} {F : ℕ → ℝ} {n : ℕ}

def omitHead (X : ℕ → ℝ) (j n : ℕ) := ∑' i, X (i+j) ^ (n+1)

lemma omit_sum (a : Padded F X) (j n : ℕ) :
    HasSum (fun i => X (i+j) ^ (n+1)) (omitHead X j n) :=
  ((summable_nat_add_iff j).mpr (a.2.2 (n+1) (by omega)).summable).hasSum

lemma omit_eq (a : Padded F X) (j n : ℕ) :
    omitHead X j n = F (n+1) - ∑ i ∈ range j, X i ^ (n+1) := by
  have v := a.2.2 (n+1) (by omega)
  rw [← v.tsum_eq,← v.summable.sum_add_tsum_nat_add j,add_sub_cancel_left]
  rfl

lemma omit_lower (a : Padded F X) (j n : ℕ) : X j ^ (n+1) ≤ omitHead X j n := by
  simpa only [zero_add,omitHead] using
    (omit_sum a j n).summable.le_tsum 0 (fun i _ => pow_nonneg (a.1 (i+j)) _)

lemma omit_upper (a : Padded F X) (j n : ℕ) :
    omitHead X j n ≤ X j ^ n * F 1 := by
  have w := (summable_nat_add_iff j).mpr (padded_linear a).summable
  have v := (padded_linear a).summable.sum_add_tsum_nat_add j
  rw [(padded_linear a).tsum_eq] at v
  have r : (∑' i, X (i+j)) ≤ F 1 :=
    (le_add_of_nonneg_left (sum_nonneg (s:=range j) (fun i _ => a.1 i))).trans_eq v
  refine le_trans (hasSum_le ?_ (omit_sum a j n) (w.hasSum.mul_left (X j ^ n)))
    (mul_le_mul_of_nonneg_left r (pow_nonneg (a.1 _) _))
  intro i
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (a.1 _) (a.2.1 (Nat.le_add_left _ _)) _) (a.1 _)

end YMCS.Marked.Stress
end
