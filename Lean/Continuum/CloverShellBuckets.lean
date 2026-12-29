import CloverShellHits
/-! An integer level witnessing a large clover gives an incident face excess. -/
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

def stepSize (β : ℝ) (j : ℕ) : ℝ := j / (4*β)
def bins (β : ℝ) (x : Fin n → Site N) (U : Field N) :=
  1 + ∑ j ∈ range (⌊β⌋₊+1), (j:ℝ)^n * hits x (stepSize β j) U

lemma bin_pos (β : ℝ) (x : Fin n → Site N) (U : Field N) : 1 ≤ bins β x U :=
  le_add_of_nonneg_right (sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (hits_nn _ _ _))

lemma bin_lower (g : 0 < β) (p : Label) (x : Fin n → Site N) (i : Fin n)
    (U : Field N) (h : 1 ≤ ‖Y β U (x i) p‖) :
    (⌊‖Y β U (x i) p‖⌋₊:ℝ)^n ≤ bins β x U := by
  let j := ⌊‖Y β U (x i) p‖⌋₊
  have w : j ∈ range (⌊β⌋₊+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (Y_bound g.le _ _ _)))
  have l : (j:ℝ) ≤ ‖Y β U (x i) p‖ := Nat.floor_le (norm_nonneg _)
  have y : β*(2*stepSize β j) = (j:ℝ)/2 := by unfold stepSize; field_simp; ring
  have t := hit_large g.le p x i U (s:=stepSize β j) (by rw [y]; linarith)
  unfold bins
  refine le_add_of_nonneg_of_le zero_le_one ?_
  exact (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg j) n) t).trans
    (single_le_sum (f:=fun b : ℕ => (b:ℝ)^n * hits x (stepSize β b) U)
      (fun b _ => mul_nonneg (by positivity) (hits_nn _ _ _)) w)

end YMCS.Marked.Shell
end
