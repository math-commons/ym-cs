import BeamPanel
/-!
# Passage from five enclosures per box to the physical-time bound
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]

variable {n d m : ℕ → ℕ} {a : ℕ → ℝ} {B : ∀ i, Cube (n i)}
variable {r s : ℝ} {ν : Label → FiniteMeasure Band} {φ : ℕ → ℕ}

theorem certified {ε : ℝ} (p : ∀ i, 0 < a i)
    (u : Tendsto (fun i => a i*d i) atTop (𝓝 1))
    (w : Tendsto (fun i => a i*n i) atTop atTop)
    (l : Tendsto m atTop atTop) (e : 0 < ε) (q : 0 < r) (b : r < 1)
    (f : ∀ᶠ i in atTop, Nonempty (Panel (B i) (d i) (m i) ε r)) :
    ∃ φ ν, Joint B a φ ν ∧
      Tendsto (fun i => (B (φ i)).reading (m (φ i)*d (φ i))) atTop (𝓝 (floorValue ν)) ∧
      ∀ t : ℝ, 0 < t → 0 < jointHeat ν t - floorValue ν ∧
        jointHeat ν t - floorValue ν ≤ 2*r^t := by
  obtain ⟨φ,ν,z⟩ := joint B p w
  have h : Window B d m r := ⟨l,f.mono (fun _ y => y.some.covers),
    f.mono (fun _ y => y.some.comparison q)⟩
  have c : Contrast B d m := ⟨ε,e,f.mono (fun _ y => y.some.drop e)⟩
  exact ⟨φ,ν,z,z.decay p u w h c q b⟩

#print axioms certified

end Beam
end YMCS.Torus.WilsonLoop.Time
