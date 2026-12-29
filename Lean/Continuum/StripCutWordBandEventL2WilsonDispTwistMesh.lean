import StripCutWordBandEventL2WilsonDispTwistDominate
/-! For a positive physical smearing radius one can choose a dyadic strip length within the allowed interval with uniformly bounded beta divided by length. -/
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
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

def budget (R g z : ℝ) := 16 / (R*g*z)

lemma budget_pos (p : 0 < R) (q : 0 < g) (u : 0 < z) : 0 < budget R g z := by
  unfold budget
  positivity

lemma afford_length {a : ℝ} {l : ℕ} (p : 0 < R) (q : 0 < g) (u : 0 < z) (v : 0 < a)
    (b : z/2 < a/R * (l:ℝ)) (h : l < 2*d) : Torus.beta g a ≤ budget R g z * (d:ℝ) := by
  rw [div_mul_eq_mul_div,lt_div_iff₀ p] at b
  have r : (l:ℝ) < 2*(d:ℝ) := by exact_mod_cast h
  rw [Torus.beta,budget,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right b q,mul_lt_mul_of_pos_left r (mul_pos v q)]

theorem dyadic_width (w : Scales α R g L ψ φ) (u : 0 < z) :
    ∀ᶠ t in atTop, ∃ j : ℕ, 2^j ≤ ticksAt α R z (ψ t) ∧
      Torus.beta g (α (ψ t)) ≤ budget R g z * ((2^j:ℕ):ℝ) := by
  have f := (reading_limit w.pos w.mesh w.length u).eventually
    (lt_mem_nhds (show z/2 < z by linarith))
  filter_upwards [w.mono.tendsto_atTop.eventually f] with t b
  obtain ⟨j,h,y⟩ := exists_nat_pow_near (show 1 ≤ ticksAt α R z (ψ t) from
    positive_ticks _ _ _ _) (show 1 < (2:ℕ) by decide)
  rw [pow_succ'] at y
  exact ⟨j,h,afford_length w.length w.coupling u (w.pos _) b y⟩

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
