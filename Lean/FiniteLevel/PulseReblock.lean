import PulseBlock
/-!
# Reading the single-link perturbation in the original gauge integral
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

lemma block_angle (d : NoSelf N) (β : ℝ) (j : ℕ) (x : Base N) (r : ℝ) (b : Sample N) :
    block e β j x (angle r) b =
      kernel (Bridge.rotate src dst) (bond β j) (source e b)
        (kick (pin x r)⁻¹ b.2 (stream e b)) := by
  refine prod_congr rfl (fun s _ => prod_congr rfl fun i _ => ?_)
  by_cases h : s = 0
  · subst s
    rw [timed,if_pos rfl, Charge.spot,← bent x i (d i),poly_agree, kick,if_pos rfl]
    rfl
  · rw [timed,if_neg h,Charge.spot,deformed_zero x i (d i),poly_agree,kick,if_neg h]
    rfl

lemma reblocked (d : NoSelf N) (p : 0 ≤ β) (j k : ℕ) (x : Base N) (t : ℝ) :
    (∫ b, perturbed e β j k x (angle t) b ∂lawSample N) =
      test β j k n x t := by
  let B (z : Ribbon N n × Line N) := perturbed e β j k x (angle t) (assemble e z.1,z.2)
  have q : Continuous B :=
    ((sep e p j k x).cont _).comp
      (((assemble_cont e).comp continuous_fst).prodMk continuous_snd)
  have a (X : Rows (Links N) n) (V : Rows (Line N) n) (H : Line N) :
      B ((X,V),H) = kernel (Bridge.rotate src dst) (bond β j) X (kick (pin x t)⁻¹ H V) *
        frozen β j k X V := by
    have c : (Plane.links e (assemble e (X,V)),line e (assemble e (X,V))) = (X,V) :=
      Plane.restore e (X,V)
    simp only [B,perturbed,block_angle e d,source,stream,
      (Prod.mk.inj c).1,(Prod.mk.inj c).2]
  have h := reblock e q
  have y (b : Sample N) : B ((source e b,stream e b),b.2) =
      perturbed e β j k x (angle t) b := by
    change perturbed e β j k x (angle t) (assemble e (slices e b.1),b.2) = _
    rw [Plane.rebuild]
  simp_rw [y,a] at h
  exact h.symm

#print axioms block_angle
#print axioms reblocked

end Pulse
end YMCS.Torus.WilsonLoop.Time
