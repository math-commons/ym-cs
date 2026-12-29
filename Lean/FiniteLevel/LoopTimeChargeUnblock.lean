import LoopTimeChargeInteraction
/-!
# Transporting the independent-row test back to physical fields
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

lemma localize_angle (d : NoSelf N) (p : 0 ≤ β) (j k : ℕ) {f : Line N → ℂ}
    (u : Continuous f) (x : Base N) (t : ℝ) :
    (∫ b, localize e β j k f x (angle t) b ∂lawSample N) =
      tested β j k n f (pin x t) := by
  let B (z : Ribbon N n × Line N) := localize e β j k f x (angle t) (assemble e z.1,z.2)
  have q : Continuous B :=
    ((localize_sep e p j k u x).cont _).comp
      (((assemble_cont e).comp continuous_fst).prodMk continuous_snd)
  have a (X : Rows (Links N) n) (V : Rows (Line N) n) (H : Line N) :
      B ((X,V),H) = f (closing H V) *
      (kernel (Bridge.rotate src dst) (bond β j) X (twist (pin x t)⁻¹ (follow H V) V) *
        frozen β j k X V) := by
    have c : (Plane.links e (assemble e (X,V)),line e (assemble e (X,V))) = (X,V) :=
      Plane.restore e (X,V)
    simp only [B,localize,interaction_angle e d,loop,frame,source,stream,
      (Prod.mk.inj c).1,(Prod.mk.inj c).2]
  have h := reblock e q
  have y (b : Sample N) : B ((source e b,stream e b),b.2) =
      localize e β j k f x (angle t) b := by
    change localize e β j k f x (angle t) (assemble e (slices e b.1),b.2) = _
    rw [Plane.rebuild]
  simp_rw [y,a] at h
  exact h.symm

end Charge

#print axioms Charge.localize_angle

end YMCS.Torus.WilsonLoop.Time
