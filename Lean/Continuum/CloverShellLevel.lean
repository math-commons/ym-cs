import CloverShellRoom
import CloverShellBaseline
/-! Compare the paired logarithmic price to the two scalar free energies and the signed half-box normalization ratio. -/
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
variable {δ : ℝ} {i : ℕ}

lemma positive_re (N : Shape) (g : 0 ≤ β) (k : ℤ) :
    ‖Z N β k‖ = (Z N β k).re := by
  obtain ⟨q,p⟩ := strict_trace N g k
  conv_lhs => rw [q,Complex.norm_real,Real.norm_of_nonneg p.le]

lemma pure_mass (N : Shape) (g : 0 ≤ β) : mass N (Torus.gauge β) = (Z N β 0).re :=
  (total_pure g N).trans (positive_re N g 0)

lemma paired_log (N : Shape) (g : 0 ≤ β) (k : ℤ) :
    Real.log (mass N (paired β k)) = 2 * Real.log (Z N β k).re -
      Real.log (Z N β 0).re + 2 * Real.log (ratio N β k) := by
  obtain ⟨a,b⟩ := both_positive g k N
  have h : (ratio N β k)^2 * ‖Z N β k‖^2 =
      mass N (Torus.gauge β) * mass N (paired β k) := by
    rw [ratio,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (zpos g k N).ne'),majorant,
      Real.sq_sqrt (mul_pos a b).le]
  have t := congrArg Real.log h
  rw [Real.log_mul (pow_ne_zero 2 (ratio_pos g k N).ne') (pow_ne_zero 2 (zpos g k N).ne'),
    Real.log_mul a.ne' b.ne',Real.log_pow,Real.log_pow,positive_re N g k,pure_mass N g] at t
  push_cast at t
  linarith

theorem level_bounds (g : 0 ≤ β) (t : |free β 0 i| ≤ C) (v : |free β k i| ≤ C) :
    levels β k i ≤ 3*C + 4*Real.log (ratio (slab i) β k) := by
  have a := Real.log_nonneg (ratio_one_le g k (slab i))
  have b := Real.log_nonneg (ratio_one_le g k (board 1 i))
  obtain ⟨y,z⟩ := abs_le.mp t
  have l := (abs_le.mp v).2
  unfold free surplus at y z l
  unfold levels surplus
  simp only [paired_log _ g,pure_mass _ g]
  apply max_le <;> linarith

end YMCS.Marked.Shell
end
