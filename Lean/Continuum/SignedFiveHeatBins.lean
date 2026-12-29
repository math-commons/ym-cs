import SignedFiveCharged
/-! Resolve a local factor into bounded tests supported on successive energy levels. -/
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
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

def HeatFactor (F : Field N → ℂ) := Box 7 F ∧ ∀ U, ‖F U‖ ≤ 2 * cost 6 U

def binFee (β : ℝ) (j : ℕ) : ℝ := ((j:ℝ)+1)/β
def binLevel (β : ℝ) (j : ℕ) : ℝ := (j:ℝ)/(2*β)
def binNo (β : ℝ) (F : Field N → ℂ) (U : Field N) := ⌊β * ‖F U‖⌋₊

def heatBin (β : ℝ) (j : ℕ) (F : Field N → ℂ) (U : Field N) : ℂ :=
  if binNo β F U = j then F U / (binFee β j:ℂ) else 0

lemma fee_pos (a : 0 < β) (j : ℕ) : 0 < binFee β j := by unfold binFee; positivity

lemma HeatFactor.box (h₀ : HeatFactor F) (a : 0 < β) (j : ℕ) : Box 7 (heatBin β j F) := by
  refine ⟨?_,?_,?_⟩
  · have z : Measurable (binNo β F) := (measurable_const.mul h₀.1.meas.norm).nat_floor
    exact Measurable.ite (measurableSet_eq_fun z measurable_const)
      (h₀.1.meas.div_const _) measurable_const
  · intro U
    rw [heatBin]
    split
    · next e =>
        rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (fee_pos a j).le,
          div_le_one (fee_pos a j),binFee,le_div_iff₀ a,← e,mul_comm]
        exact (Nat.lt_floor_add_one _).le
    simp
  intro U V e
  unfold heatBin binNo
  rw [h₀.1.localize U V e]

lemma HeatFactor.rare (h₀ : HeatFactor F) (a : 0 < β) (j : ℕ) :
    Rare 6 (binLevel β j) (heatBin β j F) := by
  intro U e
  have t₀ : binNo β F U = j := by
    by_contra x₀
    exact e (if_neg x₀)
  rw [binLevel,div_le_iff₀ (by positivity),← t₀]
  refine (Nat.floor_le (mul_nonneg a.le (norm_nonneg (F U)))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (h₀.2 U) a.le]

lemma HeatFactor.expand (h₀ : HeatFactor F) (a : 0 < β) (U : Field N) :
    F U = ∑ j ∈ range (⌊β⌋₊+1), (binFee β j:ℂ) * heatBin β j F U := by
  have t₀ : binNo β F U ∈ range (⌊β⌋₊+1) := mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (mul_le_of_le_one_right a.le (h₀.1.small U))))
  rw [sum_eq_single_of_mem _ t₀]
  · rw [heatBin,if_pos rfl,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (fee_pos a _).ne')]
  intro j _ y
  rw [heatBin,if_neg (Ne.symm y),mul_zero]

end YMCS.Marked.Shell.LocalPhase
end
