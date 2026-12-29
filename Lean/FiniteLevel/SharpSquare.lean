import SharpEdit
/-!
# A transverse square costs order inverse square root coupling
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open Torus.WilsonLoop Torus.WilsonLoop.Time MomentCap Mirror
open LatticePaths Torus.Vacuum Bridge Torus.WilsonLoop.Average
open scoped Matrix.Norms.L2Operator
namespace Detour
variable {β r d δ : ℝ} {k : ℤ} {e : Place N}

variable {t : Stamp N} {L : List (Layer N 2)}

namespace Sharp
open LocalDet Vacuum.Forest
variable {c D : ℝ} {A B : Layer N i}

lemma detector (o : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Funded N β k D c)
    (t : Stamp N) (L : List (Layer N 2)) (f j : States N) (x : Plane.Base N)
    (q : ∀ U, (point (slice t U)).d f j ≤ √(2 * SiteCut.mark true (Plane.join x t,2) U)) :
    (probe o β k t L).dist f j ≤ rate β c := by
  apply ciSup_le
  intro y
  refine edit (A:=layer t (y.1*f*y.2)) (B:=layer t (y.1*j*y.2))
    o p b w (Plane.join x t) rfl rfl ?_ L
  intro U
  refine (trace_bound (y.1*f*y.2) (y.1*j*y.2) (slice t U)).trans ?_
  change (point (slice t U)).d (y.1*f*y.2) (y.1*j*y.2) ≤ _
  rw [InvariantDistance.right,InvariantDistance.left]
  exact q U

lemma forward_cost (o : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Funded N β k D c)
    (t : Stamp N) (L : List (Layer N 2)) (x : Site N) (a j : Axis) :
    (randomLinks N).plaquette (probe o β k t L).metric x (a,false) (j,false) ≤
      rate β c := by
  apply detector o p b w t L _ _ (x 0,x 1)
  intro U
  let X := slice t U
  let d := √(2 * SiteCut.mark true (Plane.join (x 0,x 1) t,2) U)
  change localArea X x (a,false) (j,false) ≤ d
  have diag (k : Axis) : localArea X x (k,false) (k,false) ≤ d := by
    rw [localArea,Links.plaquette,InvariantDistance.zero]
    exact Real.sqrt_nonneg _
  have side (k : Axis) : localArea X x (k,false) (2,false) ≤ d := by
    rw [forward_area,time_face]
    exact Real.sqrt_nonneg _
  have xy : localArea X x (0,false) (1,false) ≤ d := by
    rw [forward_area,flat_face]
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg (by norm_num) (mark_nn _ _ _))).mpr
    rw [wilson_norm]
    exact le_rfl
  have cases₀ : ∀ i j : Axis, i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ j=2 ∨ i=2 := by decide
  rcases cases₀ a j with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | rfl | rfl
  · exact diag _
  · exact xy
  · rw [localArea,Links.plaquette,symmetric_point]; exact xy
  · exact side _
  · rw [localArea,Links.plaquette,symmetric_point]; exact side _

#print axioms detector
#print axioms forward_cost

end Sharp
end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
