import StripCutWordBandRetreat
/-! Late readings at any fixed integer delay converge on the same sequence as the four initial observations, with the total number of slots unchanged. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

def late (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i r x y a t : ℕ) :=
  exactValue (Torus.beta g (α (ψ t))) k (U i (φ a) (ψ t))
    (reserve α R (L (φ a)-2*H i-4) r (ψ t))
    (arcSlots α R 1 r (ψ t)) (ticksAt α R 1 (ψ t)) x y

def Late (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (A : Law) (ι : ℕ → ℕ) :=
  ∀ i r x y, x+y=3 → Nested (late g k U H ψ φ i r x y) (A.data (1+r+y) (ι i) (ι i)).re

theorem moving_box (v : Unified g k U H₀ μ ψ φ C₀ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop)
    (w : ∀ j, Width α R (D j) (H₀ j)) : Late g k U H₀ ψ φ A id := by
  intro i r x y u
  have h : (x:ℝ)+y=3 := by exact_mod_cast u
  refine (v.moving p z q a l w i (by positivity : (0:ℝ) < 1+r+y)
    (fun t j => reserve α R (L t-2*H₀ i-4) r j + x*ticksAt α R 1 j)
    (fun _ j => arcSlots α R 1 r j + y*ticksAt α R 1 j) ?_
    (.of_forall fun _ => fill p z a (arctime p z a one_pos r) y)).real
  filter_upwards [l.eventually (eventually_gt_atTop ((r:ℝ)+2*H₀ i+4))] with j e
  have b : (r:ℝ) < L j-2*H₀ i-4 := by linarith only [e]
  rw [show L j-2*H₀ i-(1+r+y) = L j-2*H₀ i-4-r+x by linarith only [h]]
  exact fill p z a (fits p z a b).2 x

theorem late_original (v : Original g k U H₀ ψ φ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (l : Tendsto L atTop atTop)
    (w : ∀ j, Width α R (D j) (H₀ j)) : Late g k U H₀ ψ φ A Nat.succ := by
  obtain ⟨C,h⟩ := v.unified
  have b : ∀ n, Width α R (addZero D n) (addZero H₀ n) := by
    rintro (_|n)
    · simpa [Width,addZero,duration] using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R
    exact w n
  exact fun i => moving_box h p z q r l b (i+1)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
