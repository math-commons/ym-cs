import SignedFivePowerJet
import SignedFiveCurveScale
/-! Restore the physical power and its derivatives after centering. -/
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
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

def scaleFee (h n : ℕ) (K : ℝ) := 2^h * (‖((1:ℂ)/64)^n‖ * (2^h*5)^(4*n)) * K

lemma BJet.physical (a : BJet (betaCell q) D h K f) (u : 1 ≤ D) (v : 0 ≤ K) (n : ℕ) :
    BJet (betaCell q) D h (scaleFee h n K * scaleCount q^(4*n))
      (fun b => microScale b ^ n * f b) := by
  have p := count_positive q
  have g := zero_le_one.trans u
  have j₀ := (power_jet q h (4*n) u).scale (((1:ℂ)/64)^n)
  simp only [microScale,mul_pow,← pow_mul]
  exact (j₀.mul a (by positivity) v g).more g (by unfold scaleFee; exact le_of_eq (by ring))

end YMCS.Marked.Shell.LocalPhase
end
