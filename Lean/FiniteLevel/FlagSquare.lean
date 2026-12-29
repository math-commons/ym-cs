import FlagRead
/-!
# The detector distance of the two routes around a spatial plaquette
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

lemma detect_local (h : Tail N β k r δ) (u : 0 < r)
    (g : 0 < d) (t : Stamp N) (L : List (Layer N 2)) (f j : States N)
    (q : ∀ U, SiteCut.mark true e U < 2*r →
      (point (slice t U)).d f j ≤ d) :
    (probe h.1 β k t L).dist f j ≤ amount d δ := by
  apply ciSup_le
  intro p
  refine local_edit (e:=e) (A:=layer t (p.1*f*p.2)) (B:=layer t (p.1*j*p.2))
    h u g rfl ?_ L
  intro U w
  refine (trace_bound (p.1*f*p.2) (p.1*j*p.2) (slice t U)).trans ?_
  change (point (slice t U)).d (p.1*f*p.2) (p.1*j*p.2) ≤ d
  rw [InvariantDistance.right,InvariantDistance.left]
  exact q U w

lemma one_square (h : Tail N β k r δ) (u : 0 < r) (t : Stamp N)
    (L : List (Layer N 2)) (x : Site N) (a b : Axis) :
    (randomLinks N).plaquette (probe h.1 β k t L).metric x (a,false) (b,false) ≤
      amount (Real.sqrt (4*r)) δ := by
  let e : Place N := (Plane.join (x 0,x 1) t,2)
  let d := Real.sqrt (4*r)
  have p : 0 < d := by unfold d; positivity
  apply detect_local (e:=e) h u p
  intro U w
  let X := slice t U
  change localArea X x (a,false) (b,false) ≤ d
  have diag (k : Axis) : localArea X x (k,false) (k,false) ≤ d := by
    rw [localArea,Links.plaquette,InvariantDistance.zero]
    exact p.le
  have side (k : Axis) : localArea X x (k,false) (2,false) ≤ d := by
    rw [forward_area,time_face]
    exact p.le
  have xy : localArea X x (0,false) (1,false) ≤ d := by
    rw [forward_area,flat_face]
    change Vacuum.defect (face U (Plane.join (x 0,x 1) t) 0 1) < 2*r at w
    unfold d
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [wilson_norm]
    unfold Vacuum.defect at w
    linarith only [w]
  have cases₀ : ∀ i j : Axis, i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ j=2 ∨ i=2 := by decide
  rcases cases₀ a b with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | rfl | rfl
  · exact diag _
  · exact xy
  · rw [localArea,Links.plaquette,symmetric_point]; exact xy
  · exact side _
  · rw [localArea,Links.plaquette,symmetric_point]; exact side _

#print axioms detect_local
#print axioms one_square

end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
