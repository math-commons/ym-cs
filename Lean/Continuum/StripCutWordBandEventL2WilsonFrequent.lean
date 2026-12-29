import StripCutWordBandEventL2WilsonExcite
import StripCutWordBandEventL2WilsonRare
/-! The upper energy bound passes a lower observation to the selected limit even at cofinal volumes and cofinal meshes. A diagonal sequence alone need not have this property. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

lemma eventually_near {f : ℕ → ℕ → ℝ} (h : Nested f x) (u : x < c) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, f a t < c := by
  obtain ⟨_,b,d⟩ := h
  filter_upwards [b.eventually (gt_mem_nhds u),d] with a q y
  exact y.eventually (gt_mem_nhds q)

lemma cofinal_lower {f : ℕ → ℕ → ℝ} (h : Nested f x)
    (q : ∃ᶠ a in atTop, ∃ᶠ t in atTop, c ≤ f a t) : c ≤ x := by
  by_contra! u
  obtain ⟨a,l,v⟩ := (q.and_eventually (eventually_near h u)).exists
  obtain ⟨t,b,d⟩ := (l.and_eventually v).exists
  exact d.not_ge b

def CofinalPower (g : ℝ) (k : ℤ) (V : Slices α R L)
    (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∃ᶠ a in atTop, ∃ᶠ t in atTop, c ≤ powerAt g k V ψ φ i 0 a t

theorem cofinal_excited (w : Scales α R g L ψ φ)
    (v : Late g k V (fun _ => 0) ψ φ A Nat.succ) (p : 0 < c)
    (h : CofinalPower g k V ψ φ i c) :
    Excited A ∧ 4*c ≤ ‖center (origin A (i+1))‖^2 := by
  have b : c ≤ Mixed.step A.data (i+1) 0 - Mixed.step A.data (i+1) 1 := by
    refine cofinal_lower (v.smooth i 0) ?_
    refine (h.and_eventually (live w k V i 0)).mono fun a y => ?_
    refine (y.1.and_eventually y.2).mono fun t q => ?_
    exact q.1.trans (q.2.2.1.trans (w.bounds k V (fun _ => 0) i 0 a t).2.2.2.1)
  have d : 4*c ≤ ‖center (origin A (i+1))‖^2 := by
    linarith only [b,sharp_step A (i+1),(step_decreases A (i+1) 0).1]
  refine ⟨⟨_,P_center (origin A (i+1)),?_⟩,d⟩
  by_contra! u
  have z := le_antisymm u (norm_nonneg _)
  rw [z] at d
  linarith only [d,p]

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
