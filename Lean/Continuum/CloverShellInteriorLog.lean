import CloverShellInteriorFlexible
/-! The logarithmic face window dominates any fixed multiple of the logarithmic tail scale on all earlier grids. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}

def radius (F : ℝ) := log F ^ 2 / F

lemma radius_nn (h : 0 < F) : 0 ≤ radius F := div_nonneg (sq_nonneg _) h.le

lemma log_finer (h : 0 < F) (a : 1 ≤ log F) (b : F ≤ B) :
    log B / B ≤ log F / F := by
  have i := h.trans_le b
  have u := Real.log_le_sub_one_of_pos (div_pos i h)
  rw [Real.log_div i.ne' h.ne'] at u
  have w := (le_div_iff₀ h).mp (show log B - log F + 1 ≤ B / F by linarith only [u])
  rw [div_le_div_iff₀ i h]
  nlinarith only [w,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]

lemma log_window (ht : 0 < t) (d : 0 < D) :
    ∀ᶠ F : ℝ in atTop, 0 < F ∧ ∀ B ≥ F, 32*(D*log B/B) ≤ t * radius F := by
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (32*D/t))] with F h a c
  refine ⟨h,fun B b => ?_⟩
  have e := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp c) (zero_le_one.trans a)
  calc
    _ = 32*D*(log B / B) := by ring
    _ ≤ 32*D*(log F / F) := mul_le_mul_of_nonneg_left (log_finer h a b) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc,radius,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [e]) h.le

end MarkFlow

end YMCS.Marked.Shell
end
