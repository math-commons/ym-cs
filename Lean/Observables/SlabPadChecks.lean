import SlabPadGap
import PairCubes

/-!
# Conditional spectral tests stated directly on the signed regulator
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}
variable {x : Site N} {z : ℂ}
open XJ.Match.Cross.Gram
variable {X : Site (rect a b r r)} {Y : Site (rect a b t t)}
open BoxControl Shell.Unpaired
open Chart (dim)
variable {c d : ℕ} {w : Mesh 1} {f e : Axis}
open Five.Exterior.LimitRank (Accuracy Fast pref CloseAt)
open Real
variable {P : Period → ℝ} {μ ρ : ℝ}
open Five.Exterior
open ThermalBound (Scalar)
variable {V : Fin n → Vertex}

open Five.Exterior.Slab (TwoCubes GridFits GridPass)
variable {R S : ℝ} {J : ℕ+}

theorem two_cubes_scalar (s : 0 < S) (v : 0 < R) (h : TwoCubes 1 l S R) : Scalar l 1 := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact ThermalBound.scalar_of_rank a v
    (Five.Exterior.Slab.two_cube_gap.{0} one_pos a v s h (-(P (ObservationGrid.refPeriod 1)/1^3))).1

theorem two_cubes (s : 0 < S) (v : 0 < R) (h : TwoCubes 1 l S R) :
    Spectral l ∧ Clean l := by
  have t := two_cubes_scalar s v h
  exact ⟨spectral t,clean t⟩

theorem grid_scalar (s : 0 < S) (j : 0 < r) (f : GridFits r J)
    (h : GridPass 1 l S r J) : Scalar l r := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨R,v,b⟩ := Five.Exterior.Slab.GridPass.result.{0} one_pos a s j f h
  exact ThermalBound.scalar_of_rank a v (b (-(P (ObservationGrid.refPeriod 1)/1^3))).1

theorem finite_grid (s : 0 < S) (j : 0 < r) (f : GridFits r J)
    (h : GridPass 1 l S r J) : Spectral l :=
  spectral (grid_scalar s j f h)

#print axioms two_cubes_scalar
#print axioms two_cubes
#print axioms grid_scalar
#print axioms finite_grid

end YMCS.Marked.Padding
