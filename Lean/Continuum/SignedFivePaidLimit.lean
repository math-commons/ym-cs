import SignedFiveJointFee
/-! Use the exact product formula to absorb a power of the inverse spacing per noisy link. -/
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

open Real Torus.Vacuum.Slice
variable {K : ℝ}

lemma paid_limit (o : ℕ+) (M : Shape) {s : ℝ} (g : 0 ≤ K) (e : K * noiseCost M s ρ ≤ 1) :
    (∫ V : Field M, paidNoise o K s ρ V ∂prior M) ≤ exp 1 := by
  rw [paid_average]
  have y : 0 ≤ increment K s ρ := mul_nonneg g
    (mul_nonneg (div_pos (Slice.normal_pos _) (Slice.normal_pos _)).le (exp_pos _).le)
  refine (pow_le_pow_left₀ (add_nonneg zero_le_one y)
    (show 1+increment K s ρ ≤ exp (increment K s ρ) by
      rw [add_comm]; exact add_one_le_exp _) _).trans ?_
  rw [← exp_nat_mul,exp_le_exp,count_link,increment]
  rw [noiseCost] at e
  exact le_trans (le_of_eq (by ring)) e

end YMCS.Marked.Shell.LocalPhase
end
