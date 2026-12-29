import StripCutWordBandEventL2WilsonTables
/-! Exact construction and gap tests using finite moment matrices. All degrees and coefficients can vary at the inner cutoff. -/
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

def Found (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ F d, c < fullAt g k V ψ φ i 0 a t F d

def Uniform (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i r, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ F d,
    fullAt g k V ψ φ i r a t F d ≤ (exp (-m)^(2*r)+ε)^2

lemma found_retains (w : Scales α R g L ψ φ) (h : Found g k V ψ φ i c) :
    Retains g k V ψ φ i c := by
  filter_upwards [full_test w k V i 0,h] with a b y
  filter_upwards [b,y] with t e z
  obtain ⟨F,d,q⟩ := z
  exact le_of_not_ge fun u => q.not_ge ((e c).mp u F d)

lemma retains_found (w : Scales α R g L ψ φ) (p : 0 < c) (h : Retains g k V ψ φ i c) :
    Found g k V ψ φ i (c/2) := by
  filter_upwards [full_test w k V i 0,h] with a b y
  filter_upwards [b,y] with t e z
  have v := mt (e (c/2)).mpr ((half_lt_self p).trans_le z).not_ge
  push Not at v
  exact v

structure MomentTests (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (A : Law) : Prop where
  signal : Excited A ↔ ∃ i c, 0 < c ∧ Found g k V ψ φ i c
  norm : ∀ i c, Found g k V ψ φ i c → 4*c ≤ ‖center (origin A (i+1))‖^2
  gap : ∀ m, 0 < m → (Gap A m ↔ Uniform g k V ψ φ m)

theorem criteria (b : Tests g k V ψ φ A) (w : Scales α R g L ψ φ) :
    MomentTests g k V ψ φ A := by
  refine ⟨b.signal.trans ?_,fun i c h => b.norm i c (found_retains w h),?_⟩
  · constructor
    · rintro ⟨i,c,p,h⟩
      exact ⟨i,c/2,half_pos p,retains_found w p h⟩
    rintro ⟨i,c,p,h⟩
    exact ⟨i,c,p,found_retains w h⟩
  intro m p
  rw [b.gap m p]
  constructor <;> intro h i r ε q
  · filter_upwards [full_test w k V i r,h i r ε q] with a u e
    filter_upwards [u,e] with t y z
    exact (y _).mp z
  filter_upwards [full_test w k V i r,h i r ε q] with a u e
  filter_upwards [u,e] with t y z
  exact (y _).mpr z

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
