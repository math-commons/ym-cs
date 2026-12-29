import CloverShellCutSeries
/-! Uniform signed tails with arbitrary truncation index, including moving indices. The bound also applies to the actual translated means. -/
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

variable {B : ℝ}

lemma partial_tail (h : BandCap β k N B) (p : Label) {m n : ℕ} (a : m ≤ n) :
    ‖partialMean β k N p n - partialMean β k N p m‖ ≤ amplitude B * rate^m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [partialMean,partialMean,sum_range_add,add_sub_cancel_left]
  exact ((norm_sum_le _ _).trans (sum_le_sum fun j _ => h.2 p (m+j))).trans (tail_series B m d)

def cutMean (β : ℝ) (k : ℤ) (N : Shape) (p : Label) (m : ℕ) :=
  partialMean β k N p (min m ⌈β⌉₊)

theorem cut_error (g : 0 ≤ β) (h : BandCap β k N B) (p : Label) (x : Site N) (m : ℕ) :
    ‖target β k p x - cutMean β k N p m‖ ≤ amplitude B * rate^m := by
  rw [exact_mean h.1 g,cutMean]
  rcases le_total m ⌈β⌉₊ with t|t
  · rw [min_eq_left t]
    exact partial_tail h p t
  rw [min_eq_right t,sub_self,norm_zero]
  exact mul_nonneg (amplitude_pos B).le (pow_nonneg rate_pos.le _)

lemma mean_bound (g : 0 ≤ β) (h : BandCap β k N B) (p : Label) (x : Site N) :
    ‖target β k p x‖ ≤ amplitude B := by
  simpa [cutMean,partialMean] using cut_error g h p x 0

theorem signed_centers (k : ℤ) (h : L ∈ sizes) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : Mesh 1 in approach thermalNode L,
      ∀ (p : Label) (x : Site r.sides), ‖target (beta 1 r.a) k p x‖ ≤ A := by
  obtain ⟨B,v⟩ := band_cap k h
  refine ⟨amplitude B,amplitude_pos _,?_⟩
  filter_upwards [v] with o e p x
  exact mean_bound (beta_pos o).le e p x

end Unpaired

end YMCS.Marked.Shell
end
