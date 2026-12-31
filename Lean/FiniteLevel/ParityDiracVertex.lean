import ParityWilsonBubble
/-!
# The two directed contributions to the Wilson vertex

Read the first variation at the identity in the link coordinates of
the actual projective chart. The twist is attached to the forward edge
in both orientations. No scale or color factors are absorbed.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ContDiff ComplexConjugate Matrix.Norms.Elementwise
namespace YMCS.Curvature.Block.Wilson
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal
open Continuation.Combined.Axial.RegularCover
open YMCS.Variation YMCS.Ward
variable {N : Shape}

def forward (u : Vars N) (i : Axis) (x y : Site N) (c d : Color) : ℂ :=
  if step x i = y then seam x i * algebra (fun j => u ((x,i),j)) c d else 0

lemma forward_deriv (u : Vars N) (i : Axis) (x y : Site N) (c d : Color) :
    HasDerivAt (fun t => Torus.shift (Link.field u t) i x y c d) (forward u i x y c d) 0 := by
  by_cases h : step x i = y
  · simp only [Torus.shift, forward, if_pos h]
    exact ((curve_jet (fun j => u ((x,i),j))).2 c d).const_mul _
  simp only [Torus.shift, forward, if_neg h]
  exact hasDerivAt_const _ _

def directed (u : Vars N) (i : Axis) (a b : State N) :=
  ((1 - gamma i) a.2.2 b.2.2 / 2) * forward u i a.1 b.1 a.2.1 b.2.1 +
  ((1 + gamma i) a.2.2 b.2.2 / 2) * star (forward u i b.1 a.1 b.2.1 a.2.1)

lemma directed_deriv (u : Vars N) (i : Axis) (a b : State N) :
    HasDerivAt (fun t => hop (Link.field u t) i a b) (directed u i a b) 0 := by
  have f := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (forward_deriv u i b.1 a.1 b.2.1 a.2.1)
  exact ((forward_deriv u i a.1 b.1 a.2.1 b.2.1).const_mul _).add (f.const_mul _)

def readEntry (a b : State N) : Operator N →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A a b
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem vertex_entry (u : Vars N) (a b : State N) :
    vertex N u a b = -∑ i, directed u i a b := by
  have p := der (operator_smooth (N:=N))
  rw [← zero_smul ℝ u] at p
  have q := p.comp_hasDerivAt 0 (ray_linear u)
  rw [zero_smul] at q
  have r := (readEntry a b).hasFDerivAt.comp_hasDerivAt 0 q
  change HasDerivAt (fun t : ℝ => operatorAt (t • u) a b) (vertex N u a b) 0 at r
  simp only [operatorAt,lift_line,Torus.dirac,Matrix.of_apply] at r
  exact r.unique ((HasDerivAt.fun_sum (u:=univ) (fun i _ =>
    directed_deriv u i a b)).const_sub _)

#print axioms vertex_entry
end YMCS.Curvature.Block.Wilson
end
