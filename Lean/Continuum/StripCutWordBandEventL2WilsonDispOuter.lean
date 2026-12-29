import StripCutWordBandEventL2WilsonDispInner
/-! A nested subsequence of strip laws carries an atom at the identity if the selected space is excited and each label has a positive side. -/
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

variable {a t : ℕ} {ζ₀ : ProbabilityMeasure SU}


def DoubleCluster (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) :=
  Cluster fun a => Cluster (Candidate g k α R L Z ψ φ i a)

theorem outer_atom (w : Scales α R g L ψ φ) (p : 0 < c)
    (q : 0 < P i ∨ 0 < Q i) (h : Hit g k α R L P Q Z ψ φ i c) :
    ∃ μ, DoubleCluster g k α R L Z ψ φ i μ ∧ 16*c^2 ≤ (μ : Measure SU).real {1} := by
  apply pick_cluster (u:=id) tendsto_id
  filter_upwards [inner_atom w p q h] with a z
  obtain ⟨μ,x,y⟩ := z
  exact ⟨μ,x,y.trans (atom_le_response _ _)⟩

theorem excited_atom (w : Scales α R g L ψ φ) (q : ∀ i, 0 < P i ∨ 0 < Q i)
    (b : Detection g k α R L P Q Z ψ φ A) (h : Excited A) :
    ∃ i μ, DoubleCluster g k α R L Z ψ φ i μ ∧ 0 < (μ : Measure SU).real {1} := by
  obtain ⟨i,c,p,y⟩ := b.mass.mp h
  obtain ⟨μ,u,e⟩ := outer_atom w p (q i) (often_hit p y)
  exact ⟨i,μ,u,lt_of_lt_of_le (by positivity) e⟩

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
