import BeamLaw
/-!
# Allow sites, spin, orientation, level and spatial shape to vary with the mesh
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


variable {n : ℕ}

structure Channel (n : ℕ) where
  box : Shape
  even : EvenBox box
  dates : (box 2).val = n+1
  β : ℝ
  weak : 1 ≤ β
  copies : ℕ
  site : Base box
  spin : Bool
  backward : Bool

namespace Channel
variable (C : Channel n)

def sample (j : Aux.T n) : ℂ :=
  if C.backward then reverseProfile C.dates C.spin C.site C.β C.copies j
  else profile C.dates C.spin C.site C.β C.copies j

def value (j : Aux.T n) := (C.sample j).re

theorem spectral {a : ℝ} (b : 0 < a) :
    ∃ μ, Fits a C.value μ := by
  have h := both C.dates C.spin C.site C.even C.weak C.copies b
  unfold value sample
  split_ifs
  · exact h.2
  exact h.1

theorem signs (j : Aux.T n) : 0 ≤ C.sample j ∧ ‖C.sample j‖ ≤ 12 := by
  unfold sample
  split
  · exact ⟨reverse_positive _ _ _ C.even C.weak _ _, reverse_cap _ _ _ C.even C.weak _ _⟩
  exact ⟨positive _ _ _ C.even C.weak _ _, cap _ _ _ C.even C.weak _ _⟩

lemma upper (j : Aux.T n) : C.value j ≤ 12 := (Complex.re_le_norm _).trans (C.signs j).2

lemma real (j : Aux.T n) : (C.value j:ℂ) = C.sample j :=
  Complex.ext rfl (Complex.nonneg_iff.mp (C.signs j).1).2

end Channel

#print axioms Channel.spectral
#print axioms Channel.signs
#print axioms Channel.real

end Beam
end YMCS.Torus.WilsonLoop.Time
