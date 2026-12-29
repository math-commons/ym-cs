import StripCutWordBandEventL2Scale
/-! A persistent positive integral norm and an exponential upper bound on that norm exactly capture the two tests. The near optimizers may vary with the cutoff. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

def Retains (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, c ≤ powerAt g k V ψ φ i 0 a t

def Drops (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i r, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    powerAt g k V ψ φ i r a t ≤ (exp (-m)^(2*r)+ε)^2

theorem response (w : Scales α R g L ψ φ) :
    (∃ i κ, 0 < κ ∧ Relative g k V ψ φ i κ) ↔
      ∃ i κ, 0 < κ ∧ Retains g k V ψ φ i κ := by
  constructor
  · rintro ⟨j,b,p,h⟩
    refine ⟨j,b,p,?_⟩
    filter_upwards [live w k V j 0,h] with a l x
    filter_upwards [l,x] with t q y
    obtain ⟨v,d,f⟩ := y
    have z := (q.2.2 _ (information_nn _ _)).mp le_rfl v
    exact le_of_mul_le_mul_left (f.trans z) d
  rintro ⟨j,b,p,h⟩
  refine ⟨j,b/2,half_pos p,?_⟩
  filter_upwards [live w k V j 0,h,scaled w k V j 0] with a l x u
  filter_upwards [l,x,u] with t q y a
  have e := mt (q.2.2 (b/2) (half_pos p).le).mpr ((half_lt_self p).trans_le y).not_ge
  push Not at e
  obtain ⟨v,z⟩ := e
  have d := (range_sliceVar w k _ 0 t v).1
  refine ⟨v,lt_of_le_of_ne d ?_,z.le⟩
  intro r
  have g := a v
  rw [← r,zero_mul] at g z
  exact z.not_ge g

theorem decay (w : Scales α R g L ψ φ) :
    RelativeDecay g k V ψ φ m₀ ↔ Drops g k V ψ φ m₀ := by
  constructor <;> intro h i r ε p
  · filter_upwards [live w k V i r,h i r ε p] with a b l
    filter_upwards [b,l] with t y z
    exact (y.2.2 _ (sq_nonneg _)).mpr z
  filter_upwards [live w k V i r,h i r ε p] with a b l
  filter_upwards [b,l] with t y z
  exact (y.2.2 _ (sq_nonneg _)).mp z

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
