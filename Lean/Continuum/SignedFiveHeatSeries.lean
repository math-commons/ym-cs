import SignedFiveHeatBins
/-! Sum the prices of all energy bins at fixed product order. -/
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

def falloff (d : ℕ) := 1/(32*(d:ℝ))
def binCost (d j : ℕ) : ℝ := ((j:ℝ)+1) * Real.exp (-(falloff d) * j)
def heatFee (d : ℕ) : ℝ := 1 + ∑' j, binCost d j

lemma heat_ge (d : ℕ) : 1 ≤ heatFee d :=
  le_add_of_nonneg_right (tsum_nonneg fun j => by unfold binCost; positivity)

lemma bins_le (a : 0 < d) (m : ℕ) : ∑ j ∈ range m, binCost d j ≤ heatFee d := by
  have g : 0 < falloff d := by unfold falloff; positivity
  have x : Summable (binCost d) := by
    have y := (Real.summable_pow_mul_exp_neg_nat_mul 1 g).add
      (Real.summable_pow_mul_exp_neg_nat_mul 0 g)
    unfold binCost
    simpa only [add_mul,pow_one,pow_zero,Pi.add_apply] using y
  exact (x.sum_le_tsum _ fun j _ => by unfold binCost; positivity).trans
    (le_add_of_nonneg_left zero_le_one)

lemma charged_discount (a : 0 < β) (h₀ : 0 < d) (j : ℕ) (B t Y : ℝ) :
    binFee β j * (Y * jointPrice d B β (binLevel β j + t)) =
      binCost d j * (Y * jointPrice d B β t / β) := by
  have e : (d:ℝ)*B - β*((binLevel β j + t)/d)/16 =
      -(falloff d) * j + ((d:ℝ)*B - β*(t/d)/16) := by
    unfold falloff binLevel
    field_simp
    ring
  rw [binFee,jointPrice,e,Real.exp_add,binCost,jointPrice]
  ring

lemma charged_sum (a : 0 < β) (h₀ : 0 < d) (B t : ℝ) (m n : ℕ) :
    ∑ j ∈ range m, binFee β j * ((heatFee d / β)^n * jointPrice d B β (binLevel β j + t)) ≤
      (heatFee d / β)^(n+1) * jointPrice d B β t := by
  simp_rw [charged_discount a h₀]
  rw [← sum_mul]
  have u := zero_le_one.trans (heat_ge d)
  have v : 0 ≤ jointPrice d B β t := by unfold jointPrice; positivity
  exact (mul_le_mul_of_nonneg_right (bins_le h₀ m) (by positivity)).trans_eq (by ring)

end YMCS.Marked.Shell.LocalPhase
end
