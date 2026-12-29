import SignedFiveJointSignal
/-! The rejection of the exact joint cut obeys the same two bounds as rejection of the output. -/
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

theorem Sound.core_both (r₀ : Sound k q o j M) (W : Field M)
    (E : Finset (Site (Cells.fine o M))) (u : Site (Cells.fine o M) → Probe)
    (a : ∀ i ∈ E, block (spanFine o) 2 (u i)) :
    let D := spoiled o W (noiseLevel o q)
    let T := heldRead (beta 1 q.a) k (coreCut o M (cooling o q)).reject (inserted E u) W
    (quiet W (noiseLevel o q) → ‖T‖ ≤ surcharge q (patchWidth o) E.card * q.a^(j+1)) ∧
    ‖T‖ ≤ 4*surcharge q (patchWidth o) (E.card+D.card) := by
  have y := r₀.estimates _ id Function.injective_id _
    (guardedTests o (cutLevel o q) W) _ (by
      change portion o / _ * cutLevel o q ≤ portion o * cutLevel o q / _
      rw [div_mul_eq_mul_div])
    (r₀.joint_signal W) (guarded_local o W _) E u a (spoiled o W (noiseLevel o q)) univ
  dsimp only
  rw [held_rest (J:=inserted E u) _ _ _ _
    (Complex.continuous_ofReal.measurable.comp (prod_meas E u)) (inserted_small _ _),
    r₀.as_joint]
  refine ⟨fun b => ?_,y.2⟩
  rw [spoiled,dirty_none b,image_empty]
  exact y.1

end YMCS.Marked.Shell.LocalPhase
end
