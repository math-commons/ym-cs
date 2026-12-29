import TorusMarkNormal
/-! Turn any diagonal entry into a spatial mask by cyclic symmetry of the regulator. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}


open Bridge.Chart
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion.Twist

lemma shape_as_box (N : Shape) (h : 4 ≤ (N 2).val) :
    ∃ A B m l, N = Conditional.box A B m l := by
  refine ⟨(N 0).val,(N 1).val,(N 2).val - 4,0,?_⟩
  have i := (N 0).property
  have j := (N 1).property
  funext a
  apply Subtype.ext
  fin_cases a
  · change (N 0).val = max 1 (N 0).val
    exact (max_eq_right i).symm
  · change (N 1).val = max 1 (N 1).val
    exact (max_eq_right j).symm
  change (N 2).val = max 1 ((N 2).val-4+1+(0+1)+2*(0+1))
  omega

def RangeAt (β : ℝ) (k : ℤ) (N : Shape) (i : Axis) :=
  0 ≤ (target β k (diag i) (0 : Site N)).re ∧ (target β k (diag i) (0 : Site N)).re ≤ β

lemma axis_normal (g : 0 ≤ β) (k : ℤ) (h : 4 ≤ (N 2).val) : RangeAt β k N 2 := by
  obtain ⟨A,B,m,l,rfl⟩ := shape_as_box N h
  unfold RangeAt
  rw [target_const _ _ _ _ (corner A B m l)]
  exact normal_range g k A B m l

lemma propagate {i : Axis} (e : RangeAt β k (N ∘ cyc) i) : RangeAt β k N (cyc i) := by
  unfold RangeAt at e ⊢
  rwa [← diag_cycle]

theorem axis_bound (g : 0 ≤ β) (k : ℤ) (h : ∀ i, 4 ≤ (N i).val) (i : Axis) :
    RangeAt β k N i := by
  have p := propagate (N:=N) (axis_normal g k (h (cyc 2)))
  have q := propagate (N:=N) (propagate (N:=N ∘ cyc) (axis_normal g k (h (cyc (cyc 2)))))
  fin_cases i
  · exact p
  · exact q
  exact axis_normal g k (h 2)

end YMCS.Marked.Stencil
end
