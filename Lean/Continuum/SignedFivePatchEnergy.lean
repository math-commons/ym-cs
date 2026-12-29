import SignedFivePatchDense
/-! Uniformly large patch energy forces a failed plaquette in the same translated patch. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {η K : ℝ}

def divisor (m : ℕ) : ℝ := 1 + Fintype.card (Slots m) * (Fintype.card Axis:ℝ)

lemma divisor_pos (m : ℕ) : 0 < divisor m := by unfold divisor; positivity

lemma energy_alarm (U : Field N) (p : 0 < t) (a : t ≤ cost m U) :
    U ∈ alarm N m (t/divisor m) := by
  by_contra e
  have z (x : Slots m) (j : Axis) :
      Vacuum.defect (Torus.face U (atSlot N x) (j+1) (j+2)) ≤ t/divisor m := by
    exact le_of_not_gt fun h => e
      (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨j,h⟩⟩)
  have b : cost m U ≤ ∑ _ : Slots m, ∑ _ : Axis, t/divisor m :=
    sum_le_sum fun x _ => sum_le_sum fun j _ => z x j
  simp only [sum_const,card_univ,nsmul_eq_mul] at b
  rw [← mul_assoc,← mul_div_assoc,le_div_iff₀ (divisor_pos _)] at b
  have v := mul_le_mul_of_nonneg_right a (divisor_pos m).le
  unfold divisor at *
  linarith

lemma patch_of_rare (b : ∀ d, m+1 ≤ (N d).val) (h : Box m F)
    (g : Rare m t F) (p : 0 < t) (j : Fin 4) :
    PatchSignal (m+1) m (t/divisor m) (mask h j) := by
  refine ⟨mask_local h j 2,fun M U e => energy_alarm _ p ?_⟩
  rw [← lift_cost b U]
  apply g
  intro y
  apply e
  fin_cases j <;> simp [mask,coord,y]

end YMCS.Marked.Shell.LocalPhase
end
