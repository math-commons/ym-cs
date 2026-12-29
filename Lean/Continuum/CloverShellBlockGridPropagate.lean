import CloverShellBlockGridSquare
/-! The positive product bound is preserved when taking absolute values only at the first failed cut. -/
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
variable {f : Comparison.Test M} {S : Field M → ℂ} {V : Field M → ℝ}

lemma event_pair (f : Comparison.Test M) (h : J.good) :
    Pair ((eventCost f J.a : ℝ):ℂ) (f.pure J) (f.doubled J) := by
  have a : 0 ≤ f.pure J := integral_nonneg (f:=fun U => J.e U * f.w U) (μ:=prior M) (fun U => mul_nonneg (h U).left (f.lo U))
  have b : 0 ≤ f.doubled J := integral_nonneg (f:=fun U => J.p U * f.w U) (μ:=prior M) (fun U => mul_nonneg (h U).right (f.lo U))
  refine Pair.make a b ?_
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact Laws.total_test h f.w f.meas f.lo f.hi

lemma failed_value {s : ℝ} (c : Cut l M) (hs : 0 ≤ s)
    {u : Field (Torus.Cells.fine l M) → ℝ} (h : Integrable u (prior _)) :
    (∫ U, u U * (c.fail hs).w U ∂prior _) =
      (∫ U, u U ∂prior _) - ∫ V, c.applyK s u V ∂prior M := by
  let f := Comparison.Test.sure M
  have b : (∫ V, c.applyK s u V ∂prior M) =
      ∫ U, u U * (Comparison.Test.back c hs f).w U ∂prior _ := by
    simpa only [Comparison.Test.sure,one_smul,smul_eq_mul,mul_comm,f,one_mul] using
      Comparison.Test.adjoint c f hs h
  rw [b,← integral_sub h ((Comparison.Test.back c hs f).weight h)]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by simp only [c.complement hs,mul_sub,mul_one,f]
end MarkFlow

end YMCS.Marked.Shell
end
