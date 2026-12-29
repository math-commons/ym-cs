import CloverShellAcceptedLarge
/-! Retain the complex sign of each excess instead of taking absolute values across the entire event. -/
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
variable {Y : Field N → ℂ} {f : Comparison.Test N}

def signedEvent (f : Comparison.Test N) (T : Field N → ℂ) :=
  ∫ U, f.w U • T U ∂prior N

def signedExcess (f : Comparison.Test N) (K : ℝ) (Y T : Field N → ℂ) :=
  signedEvent f (fun U => beyond K (Y U) (T U))

lemma signedExcess_bound (f : Comparison.Test N) (a : 0 ≤ K) (Y T : Field N → ℂ) :
    ‖signedExcess f K Y T‖ ≤ excessCost f K Y T := by
  refine (event_bound f (fun U => beyond K (Y U) (T U))).trans_eq ?_
  simp only [eventCost,excessCost,beyond_size a]

theorem signedEvent_gap (f : Comparison.Test N) (a : 0 ≤ K)
    (y : Integrable Y (prior N)) (z : Measurable Y)
    (h : Integrable T (prior N)) (v : Measurable T) :
    ‖signedEvent f T - signedExcess f K Y T‖ ≤ K * eventCost f Y := by
  let b := fun U => beyond K (Y U) (T U)
  have m : Measurable b := by unfold b beyond; fun_prop
  have i : Integrable b (prior N) := by
    refine h.norm.mono' m.aestronglyMeasurable (Eventually.of_forall fun U => ?_)
    simp only [b,beyond_size a]
    exact max_le (sub_le_self _ (mul_nonneg a (norm_nonneg _))) (norm_nonneg _)
  have ht : Integrable (fun U => f.w U • T U) (prior N) := h.bdd_smul 1 f.meas.aestronglyMeasurable (Eventually.of_forall f.bdd)
  have hi : Integrable (fun U => f.w U • b U) (prior N) := i.bdd_smul 1 f.meas.aestronglyMeasurable (Eventually.of_forall f.bdd)
  change ‖(∫ U, f.w U • T U ∂prior N) - ∫ U, f.w U • b U ∂prior N‖ ≤ _
  rw [← integral_sub ht hi,eventCost,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (ht.sub hi).norm
    ((f.weight y.norm).const_mul K) fun U => ?_)
  simp only [← smul_sub,norm_smul,Real.norm_of_nonneg (f.lo _)]
  rw [mul_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (beyond_gap a _ _) (f.lo _)

end MarkFlow

end YMCS.Marked.Shell
end
