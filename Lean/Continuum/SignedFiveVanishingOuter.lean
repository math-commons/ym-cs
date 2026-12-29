import SignedFiveJointPhysical
/-! For the core window the accepted integrand is identically zero outside the coarse flat set. -/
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

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

open Torus.Vacuum.Slice
variable {B : ℝ}

variable {J : Field (Cells.fine o M) → ℂ}

lemma already_inside (o : ℕ+) (M : Shape) (B τ : ℝ) (T : Field (Cells.fine o M) → ℂ) :
    signedEvent (Forest.exterior M (MarkFlow.radius B))
      ((coreCut o M B).applyK (B/τ) T) = 0 := by
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun V => ?_
  change (Forest.exterior M (MarkFlow.radius B)).w V • (coreCut o M B).applyK (B/τ) T V = 0
  by_cases v : flat (MarkFlow.radius B) V
  · simp [Forest.exterior,Comparison.Test.restrict,Comparison.Test.sure,v]
  have e (U : Field (Cells.fine o M)) : (coreCut o M B).accept U V = 0 := by
    by_contra h
    exact v ((Forest.core_iff B U V).mp h).2.1
  simp only [Cut.applyK,Cut.K,e,mul_zero,zero_smul,integral_zero,smul_zero]

lemma core_loss (q : Mesh 1) (k : ℤ) (o : ℕ+) (M : Shape) (p : 0 ≤ cooling o q/τ)
    (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine o M)) :
    discarded (Forest.coreWindow o M (cooling o q)) τ k q p d a z =
    cutLoss (beta 1 q.a) k (coreCut o M (cooling o q)) p (physicalWord q d a z) := by
  rw [discarded,defects,Forest.core_window,already_inside,add_zero,signedEvent,cutLoss,Torus.expectation]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [pushedWord,Complex.real_smul]
  ring

end YMCS.Marked.Shell.LocalPhase
end
