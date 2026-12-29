import CentralSheets
/-!
# Remove the spin sheets only after integrating the full complex weight
Each link is multiplied by a fixed central element. Haar invariance
does not require any sign assumption on the determinant.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Lattice
open Matrix MeasureTheory Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexConjugate
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

variable {d : Steps S} {z : Signs S}

omit [Fintype S] in
lemma Sheet.hop_eq (h : Sheet d z) (U : Links S) (i : Axis) (x y : S) (a b : Color) :
    shift d 1 (sheet z * U) i x y a b = shift d z U i x y a b := by
  simp only [shift,Pi.mul_apply,Pi.one_apply,sheet,one_mul,enters (h.values _ _)]

omit [Fintype S] in
lemma Sheet.dirac_eq (h : Sheet d z) (U : Links S) :
    dirac d 1 (sheet z * U) = dirac d z U := by
  ext a b
  simp only [dirac,of_apply,hop,h.hop_eq]

lemma Sheet.weight_eq (h : Sheet d z) (β : ℝ) (j r : ℕ) (U : Links S) :
    weight d 1 β j r (sheet z * U) = weight d z β j r U := by
  rw [weight,weight,h.gauge_eq,h.dirac_eq]

theorem Sheet.reading_eq (h : Sheet d z) (β : ℝ) (j r : ℕ) :
    reading d z β j r = partition d β j r := by
  have e := measurePreserving_mul_left (law S) (sheet z)
  rw [partition,reading,reading,← Momentum.rearranged e (weight_int d 1 β j r)]
  exact integral_congr_ae (Eventually.of_forall fun U => (h.weight_eq β j r U).symm)

lemma rectangular (N : Shape) : Sheet (S:=Site N) Torus.step Torus.seam := by
  constructor
  · intro x i
    unfold Torus.seam
    split <;> simp
  intro x i j h
  simp [Torus.seam,Torus.step,Pi.single_eq_of_ne h.symm]

theorem ordinary (N : Shape) (β : ℝ) (j r : ℕ) :
    (partition (S:=Site N) Torus.step β j r).re = Chart.signedSum β r j N := by
  rw [← (rectangular N).reading_eq]
  exact original _ _ _ _

end Lattice

#print axioms Lattice.Sheet.hop_eq
#print axioms Lattice.Sheet.dirac_eq
#print axioms Lattice.Sheet.weight_eq
#print axioms Lattice.Sheet.reading_eq
#print axioms Lattice.rectangular
#print axioms Lattice.ordinary

end FiveBox
end YMCS.Marked.FiniteLevel
