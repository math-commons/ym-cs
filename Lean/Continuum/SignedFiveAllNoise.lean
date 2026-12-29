import SignedFiveAverageFee
/-! A full union of simultaneous failures at the first output with bounded real insertions. -/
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

def AllNoise (k : ℤ) (o : ℕ+) (τ : ℝ) (q : Mesh 1) (M : Shape) (n j : ℕ) :=
  ∀ (Y : Site M → Comparison.Test M), (∀ x, Facial x (Y x)) →
    (∀ x, Forces x (cutLevel o q) (Y x)) → ∀ S : Finset (Site M),
    ∀ (E : Finset (Site (Cells.fine o M))) (u : Site (Cells.fine o M) → Probe),
    E.card ≤ n → (∀ i ∈ E, block (spanFine o) 2 (u i)) →
    ‖outgoing (beta 1 q.a) k (cooling o q/τ) (pass Y S).rest (inserted E u)‖ ≤ q.a^(j+1)

theorem all_noise (k : ℤ) (h : L ∈ sizes) (o : ℕ+) (p : 0 < τ) (n j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M, q.sides = Cells.fine o M →
      AllNoise k o τ q M n j := by
  let w := patchWidth o
  filter_upwards [sound_grid k h o (quietPower w n (j+1)),
    noise_rate L o p (feePower w n (j+1)),spare_power L (4*exp 1) j,
    (spacing L).eventually (gt_mem_nhds zero_lt_one)] with q r b y a M e Y x v S E u z g
  have t₀ : 0 < cooling o q := div_pos (beta_pos q) (by positivity)
  have u₀ : linkFee q w n (j+1) * noiseCost M (cooling o q/τ) (noiseLevel o q) ≤ 1 := by
    rw [linkFee,inv_mul_le_iff₀ (pow_pos q.pos _),mul_one]
    exact b _ e
  refine ((r _ e).average a.le (div_pos t₀ p).le u₀ x v S E u z g).trans ?_
  rw [mul_right_comm]
  exact y

end YMCS.Marked.Shell.LocalPhase
end
