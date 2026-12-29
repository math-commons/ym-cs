import StripCutWordBandEventL2WilsonDispFrame
/-! At every fixed label, the original mesh and volume selectors eventually fit both lengths strictly inside the torus, with positive integer edge counts. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

lemma less_ticks (w : Scales α R g L ψ φ) (c : ℝ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ticksAt α R c (ψ t) < ticksAt α R (L (φ a)) (ψ t) := by
  let b := max c 1
  have z : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [(w.vol.comp w.large.tendsto_atTop).eventually (eventually_gt_atTop b)] with a u
  rw [Function.comp_apply] at u
  have h := (reading_limit w.pos w.mesh w.length z).eventually_lt
    (reading_limit w.pos w.mesh w.length (z.trans u)) u
  filter_upwards [w.mono.tendsto_atTop.eventually h] with t e
  have q : ticksAt α R c (ψ t) ≤ ticksAt α R b (ψ t) :=
    Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left c 1) w.length.le) (w.pos _).le))
  apply q.trans_lt
  have l := lt_of_mul_lt_mul_left e (div_nonneg (w.pos (ψ t)).le w.length.le)
  exact_mod_cast l

def rim (α : ℕ → ℝ) (R : ℝ) (L P Q : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i a t : ℕ) :=
  boundary (N:=spatialShape α R (L (φ a)) (ψ t)) (0,0)
    (ticksAt α R (P i) (ψ t)) (ticksAt α R (Q i) (ψ t))

theorem fits_rim (w : Scales α R g L ψ φ) (P Q : ℕ → ℝ) (i : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    Usable (0,0) (ticksAt α R (P i) (ψ t)) (ticksAt α R (Q i) (ψ t))
      (rim α R L P Q ψ φ i a t) ∧
    (rim α R L P Q ψ φ i a t).card =
      2*ticksAt α R (P i) (ψ t)+2*ticksAt α R (Q i) (ψ t) := by
  filter_upwards [less_ticks w (P i),less_ticks w (Q i)] with a x y
  filter_upwards [x,y] with t p q
  let N := spatialShape α R (L (φ a)) (ψ t)
  have e : ticksAt α R (P i) (ψ t) < (N 0).val := p.trans_le (le_max_right 1 _)
  have f : ticksAt α R (Q i) (ψ t) < (N 1).val := q.trans_le (le_max_right 1 _)
  exact ⟨usable_boundary _ (positive_ticks _ _ _ _) e (positive_ticks _ _ _ _) f,
    count _ (positive_ticks _ _ _ _) e (positive_ticks _ _ _ _) f⟩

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
