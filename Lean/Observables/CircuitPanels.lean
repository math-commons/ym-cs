import CircuitRemainder

/-!
# The same panel coefficients work for all pairs of gap lengths
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

variable {d k r t s a b : ℕ} {u : ℕ → ℝ} {β : ℝ}

open Torus Torus.Rigid Torus.Bridge Chart
open WilsonSlice TimeCycle Plane Strip
open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
open Freeze
open Dominance (markMass markMass_nn)
variable {l : ℕ} {Y : ℕ → Cutoff.Panel}
variable {W : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}
variable {L : Fin m → Input → ℂ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι}

lemma panel_sum (Y : ℕ → Cutoff.Panel) (W : ∀ j, Fin m → WilsonSlice.Mat (Y j).J)
    (r n t s j : ℕ) (c : Fin m → ℂ) :
    sequence Y W r (n+t) s j c =
      ∑ i ∈ modes (Y j), markMass (Y j) (Padding.combine (W j) c) r n i *
        (unitWeight (Cutoff.raw (Y j)) i.1 ^ (t+s) *
          unitWeight (Cutoff.raw (Y j)) i.2 ^ s) := by
  rw [Freeze.sequence,path_eq,sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [markMass,coefficient,ratio,unitWeight,show n+t+1 = n+1+t by omega,
    pow_add,mul_pow,div_pow]
  ring

theorem panel (Y : ℕ → Cutoff.Panel) (W : ∀ j, Fin m → WilsonSlice.Mat (Y j).J)
    (r n j d : ℕ) (c : Fin m → ℂ) :
    ∃ v, Controls d (unitWeight (Cutoff.raw (Y j)))
      (fun t s => sequence Y W r (n+t) s j c) v := by
  simp_rw [panel_sum]
  exact ⟨_,control_sum _ _ (markMass_nn _ _ _ _) (unit_range _)
    (fun _ _ h => div_le_div_of_nonneg_right (ordered _ h) (raw_nn ..)) _⟩

#print axioms panel_sum
#print axioms panel

end YMCS.Marked.Corner.Circuit
