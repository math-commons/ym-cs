import CloverShellBinSum
/-! Logarithm-free absolute moments of shifted clover products, at arbitrary sites and labels. -/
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

def momentBound (R B P : ℝ) (n : ℕ) :=
  (2+B)^n * (R + 12*(n:ℝ)*Real.exp P * costSum n)

def shifted (β : ℝ) (p : Fin n → Label) (x : Fin n → Site N) (d : Fin n → ℂ) (U : Field N) :=
  ∏ i, (Y β U (x i) (p i) - d i)

lemma shifted_cont (β : ℝ) (p : Fin n → Label) (x : Fin n → Site N) (d : Fin n → ℂ) :
    Continuous (shifted β p x d) := by
  unfold shifted
  exact continuous_finsetProd univ fun i _ =>
    (Y_continuous β (x i) (p i)).sub continuous_const


lemma bin_envelope {G E : Field N → ℝ} (β : ℝ) (k : ℤ)
    (b : Continuous G) (j : Integrable (fun U => ‖density β k U‖ * E U) (prior N))
    (q : ∀ U, G U ≤ B * E U) :
    variationOf β k G ≤ B * variationOf β k E := by
  have t : variationOf β k (fun U => B * E U) = B * variationOf β k E := by
    simp only [variationOf,mul_left_comm _ B,integral_const_mul,mul_div_assoc]
  have i : Integrable (fun U => ‖density β k U‖ * (B * E U)) (prior N) := by
    simp only [mul_left_comm _ B]
    exact j.const_mul B
  refine le_trans ?_ t.le
  exact div_le_div_of_nonneg_right (integral_mono
    (int_real ((density_continuous (N:=N) β k).norm.mul b)) i
    fun U => mul_le_mul_of_nonneg_left (q U) (norm_nonneg _)) (norm_nonneg _)

end YMCS.Marked.Shell
end
