import SignedFiveGrids
import SignedFiveVanishingOuter
/-! The concrete rule is the flat integral of the accepted joint density. -/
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


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

open MarkFlow Torus.Vacuum.Forest
variable {M : Shape} {o : ℕ+} {τ θ : ℝ}
variable {X : Comparison.Test N}

variable {R P : Selection}

open Torus.Vacuum.Slice
variable {H : Field (Cells.fine o M) → ℂ}

def coreIntegral (o : ℕ+) (M : Shape) (q : Mesh 1) (k : ℤ) (τ : ℝ)
    (H : Field (Cells.fine o M) → ℂ) :=
  ∫ V in Laws.flatSet M (MarkFlow.radius (cooling o q)),
    (coreWindow o M (cooling o q)).cut.applyK (cooling o q/τ)
      (fun U => density (beta 1 q.a) k U * H U) V ∂prior M

lemma core_integral (p : 0 < τ)
    (h : Integrable (fun U => density (beta 1 q.a) k U * H U) (prior _)) :
    weigh (beta 1 q.a) k (coreGate o M q p) H =
      coreIntegral o M q k τ H / Z (Cells.fine o M) (beta 1 q.a) k := by
  let D := coreCut o M (cooling o q)
  have g : 0 ≤ cooling o q/τ := (div_pos (div_pos (beta_pos q) (by positivity)) p).le
  have a := signed_last (MarkFlow.radius (cooling o q)) (D.int_apply g h)
  rw [already_inside,sub_eq_zero] at a
  rw [weigh,Torus.expectation,coreIntegral,Forest.core_window,← a]
  congr 1
  rw [show (∫ V, D.applyK (cooling o q/τ)
    (fun U => density (beta 1 q.a) k U * H U) V ∂prior M) = _ from
      (by simpa only [Comparison.Test.sure,one_smul] using
        Comparison.Test.adjoint D (Comparison.Test.sure M) g h :
        _ = ∫ U, (Comparison.Test.back D g (Comparison.Test.sure M)).w U •
          (density (beta 1 q.a) k U * H U) ∂prior _)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [coreGate,Comparison.Test.rest,Cut.complement,sub_sub_cancel,Complex.real_smul,D]
  ring

end YMCS.Marked.Shell.LocalPhase
end
