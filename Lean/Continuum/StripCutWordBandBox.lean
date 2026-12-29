import StripCutWordBandExact
import StripCutWordOSRawMoving
/-! Four free separations on a common box. The two free arcs change by opposite integer multiples of exactly the same mesh step. -/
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

def arcSlots (α : ℕ → ℝ) (R b : ℝ) (x j : ℕ) :=
  ticksAt α R b j - 1 + x * ticksAt α R 1 j

lemma arctime (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (r : 0 < R) (c : 0 < b) (x : ℕ) :
    Tendsto (fun j => duration α R j (arcSlots α R b x j)) atTop (𝓝 (b+x)) := by
  have t := (arc p z r strictMono_id c).add
    ((reading_limit p z r one_pos).const_mul (x:ℝ))
  rw [mul_one] at t
  refine t.congr' (.of_forall fun i => ?_)
  simp only [id_eq,duration,arcSlots,Cutoff.reading,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  ring

def sample (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i x y a t : ℕ) :=
  exactValue (Torus.beta g (α (ψ t))) k (U i (φ a) (ψ t))
    (ticksAt α R (L (φ a)-2*H i-4) (ψ t)-1)
    (ticksAt α R 1 (ψ t)-1) (ticksAt α R 1 (ψ t)) x y

theorem common_box (v : Unified g k U H₀ μ ψ φ C₀ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (l : Tendsto L atTop atTop)
    (w : ∀ j, Width α R (D j) (H₀ j)) (i x y : ℕ) (u : x+y=3) :
    Nested (sample g k U H₀ ψ φ i x y) (A.data (1+y) i i).re := by
  have e : (x:ℝ)+y=3 := by exact_mod_cast u
  refine (v.moving p z q r l w i (by positivity : (0:ℝ) < 1+y)
    (fun a => arcSlots α R (L a-2*H₀ i-4) x) (fun _ => arcSlots α R 1 y) ?_
    (.of_forall fun _ => arctime p z r one_pos y)).real
  filter_upwards [l.eventually (eventually_gt_atTop (4+2*H₀ i))] with a d
  rw [show L a-2*H₀ i-(1+y) = L a-2*H₀ i-4+x by linarith only [e]]
  exact arctime p z r (by linarith only [d]) x

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
