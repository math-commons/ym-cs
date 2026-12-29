import LoopStepBounds
/-!
# Moving-rate stability for the actual reflected finite-level pair
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

variable {ι : Type*} {lmt : Filter ι} {W : ι → Shape} {β : ι → ℝ}
    {i j : Axis} {l : ℕ}

variable {m n : ι → ℕ} {τ : ι → ℝ}
    {X Y P : ι → ℂ} {ε : ℝ}

def reflected (β : ι → ℝ) (l : ℕ) (i j : Axis) (m n : ι → ℕ)
    (c : ∀ x, Cut (W x)) (s : ∀ x, Site (W x)) (x : ι) :=
  Reference.joint (c x) (s x) i j (2*m x) (2*n x) (β x) l

theorem reflected_transfer (c : ∀ x, Cut (W x)) (s : ∀ x, Site (W x))
    (u : Tendsto τ lmt atTop)
    (z : ∀ᶠ x in lmt, Guard (W x) (β x) l ∧ i ≠ (c x).axis ∧ j ≠ (c x).axis)
    (v : Floor lmt τ (sample W β l i j m n)) (p : 0 < ε)
    (h : ∀ᶠ x in lmt,
      ‖X x - sample W β l i j m n x‖ ≤ Real.exp (-ε*τ x) ∧
      ‖Y x - sample W β l i j m n x‖ ≤ Real.exp (-ε*τ x) ∧
      ‖P x - reflected β l i j m n c s x‖ ≤ Real.exp (-ε*τ x)) :
    ∀ᶠ x in lmt, X x * Y x ≠ 0 ∧
      ‖P x / (X x * Y x) - reflected β l i j m n c s x /
        (sample W β l i j m n x:ℂ)^2‖ ≤ Real.exp (-(ε/5)*τ x) := by
  apply ratio_limit u v p
  filter_upwards [z,h] with x d h
  exact ⟨one_le (c x) d.2.1 d.2.2 d.1.even d.1.weak _ _ _,
    pair_le (c x) d.2.1 d.2.2 d.1.even _ _ _ _,h⟩

end Step

#print axioms Step.reflected_transfer

end YMCS.Torus.WilsonLoop.Time
