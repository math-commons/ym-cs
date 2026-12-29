import CloverShellCutMean
/-! An explicit exponentially small remainder for signed clover band sums. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}

def rate := Real.exp (-(1:ℝ)/32)
def amplitude (B : ℝ) := 2 * Real.exp B / (1-rate)

lemma rate_pos : 0 < rate := Real.exp_pos _

lemma rate_lt : rate < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

lemma amplitude_pos (B : ℝ) : 0 < amplitude B :=
  div_pos (by positivity) (sub_pos.mpr rate_lt)

lemma tail_step (B : ℝ) (j : ℕ) :
    2 * Real.exp (B - j/32) =
      amplitude B * rate^j - amplitude B * rate^(j+1) := by
  have w : Real.exp (B - j/32) = Real.exp B * rate^j := by
    rw [rate,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  rw [w,pow_succ,← mul_assoc]
  have a := sub_pos.mpr rate_lt
  unfold amplitude
  field_simp

lemma tail_series (B : ℝ) (m n : ℕ) :
    ∑ j ∈ range n, 2 * Real.exp (B - ((m+j:ℕ):ℝ)/32) ≤ amplitude B * rate^m := by
  have e := sum_range_sub' (fun j : ℕ => amplitude B * rate^(m+j)) n
  simp only [tail_step,Nat.add_assoc]
  rw [e,Nat.add_zero]
  exact sub_le_self _ (mul_nonneg (amplitude_pos _).le (pow_nonneg rate_pos.le _))

def BandCap (β : ℝ) (k : ℤ) (N : Shape) (B : ℝ) :=
  Wide N ∧ ∀ (p : Label) (j : ℕ), ‖bandMean β k N p j‖ ≤ 2 * Real.exp (B - j/32)

theorem band_cap (k : ℤ) (h : L ∈ sizes) :
    ∃ B : ℝ, ∀ᶠ r : Mesh 1 in approach thermalNode L, BandCap (beta 1 r.a) k r.sides B := by
  obtain ⟨B,_,v⟩ := band_rate k h
  refine ⟨B,?_⟩
  filter_upwards [v,wide_eventually h] with o w a
  refine ⟨a,fun p j => (bandMean_le _ _ _ _ _).trans ?_⟩
  rw [two_mul]
  exact add_le_add (w p 1 (by norm_num) j) (w p (-1) (by norm_num) j)

end Unpaired

end YMCS.Marked.Shell
end
