import CloverShellDifferenceSet
/-! Exact determinant cost for local observations over a translated window, bounded above by the global excess. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}
variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}

def localFee (A W Q : Finset (Site N)) (β : ℝ) (k : ℤ) :=
  sliceLoss A W (spreadSites A Q)ᶜ β k

lemma fee_nn (A W Q : Finset (Site N)) (β : ℝ) (k : ℤ) :
    0 ≤ localFee A W Q β k := slice_nn _ _ _ _ _

lemma fee_le (A W Q : Finset (Site N)) (g : 0 ≤ β) (k : ℤ) :
    localFee A W Q β k ≤ massAt (spreadSites A Q)ᶜ β k - 1 :=
  sub_le_sub le_rfl (mass_lower g k _)

lemma fee_global (A W Q : Finset (Site N)) (g : 0 ≤ β) (k : ℤ) :
    localFee A W Q β k ≤ ratio N β k ^ 2 - 1 :=
  (fee_le _ _ _ g k).trans (sub_le_sub (mass_upper g _ k) le_rfl)

theorem local_window (g : 0 ≤ β) (k : ℤ) (c : Projects W β f h)
    (w : A.Nonempty) (d : confined Q (fun U => f U-h U)) :
    A.card * ‖expectation β k f - expectation β k h‖^2 ≤
      localFee A W Q β k * ((collisions W Q).card * (power β f - power β h)) :=
  window_loss g k c w (confined_few d W) (window_detached (confined_iff.mp d))

end YMCS.Marked.Shell
end
