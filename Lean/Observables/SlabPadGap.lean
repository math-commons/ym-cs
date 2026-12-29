import SlabPadTest

/-!
# The infinite cube limit for the three time correlations from the scalar trace alone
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

open CircleCubes (RealizesPair)
open ThermalBound (Conclusions)
open Five.Exterior.Strip
open Cutoff.Words.Reconstruct (Excited)

def Spectral (l : ℕ) :=
  ∃ μ : ℝ, 0 < μ ∧ ∀ i : Axis, ∃ Y, RealizesPair l (diag i) Y ∧
    Conclusions (diag i) Y μ ∧ Limit (diag i) Y μ

theorem spectral (s : Scalar l r) : Spectral l :=
  from_products s (products l) (slow s)

theorem all_pairs (s : Scalar l r) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (i : Axis) (Y : Samples 2 → ℂ),
      RealizesPair l (diag i) Y → Conclusions (diag i) Y μ ∧ Limit (diag i) Y μ :=
  BoxControl.criterion s (tested s)

def Clean (l : ℕ) :=
  ∃ μ : ℝ, 0 < μ ∧ ∀ i : Axis, ∃ Y, RealizesPair l (diag i) Y ∧
    ∃ ν : FiniteMeasure Heat, CircleCubes.PlaneLimit atTop id (diag i) Y ν ∧
      ClovDiff.Clean ν μ ∧ (Excited (TimeSector.model ν) ↔ 0 < ThermalBound.signal ν)

theorem clean (s : Scalar l 1) : Clean l := by
  obtain ⟨μ,p,h⟩ := BoxControl.nondegenerate s (tested s)
  refine ⟨μ,p,fun i => ?_⟩
  obtain ⟨Y,b⟩ := (settles_iff _).mp (products l 2 le_rfl (CircleCubes.marks (diag i)))
  exact ⟨Y,b,h i Y b⟩

#print axioms spectral
#print axioms all_pairs
#print axioms clean

end YMCS.Marked.Padding
