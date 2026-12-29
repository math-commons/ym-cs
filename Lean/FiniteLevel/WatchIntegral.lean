import WatchModel
/-!
# Evaluation of the observed rotation on the original field space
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

variable {L : Type} (B : Choices (Plane.Links N) L)

variable (f : Fin (n+1) → L)
def history (U : Field N) := watch (fun i => B.fn (f i)) (Plane.links e U)
def event (s : Sample N) := history e B f s.1

lemma history_cont : Continuous (history e B f) :=
  (watch_cont (f:=fun i => B.fn (f i)) (fun _ => B.cont _)).comp (slices_cont e).fst

lemma event_cont : Continuous (event e B f) := (history_cont e B f).comp continuous_fst
lemma event_le (s : Sample N) : ‖event e B f s‖ ≤ 1 :=
  watch_le (f:=fun i => B.fn (f i)) (fun _ => B.size _) _

def numbered (β : ℝ) (j k : ℕ) (x : Base N) (z : ℂ) (b : Sample N) :=
  event e B f b * perturbed e β j k x z b

lemma numbered_sep (p : 0 ≤ β) (j k : ℕ) (x : Base N) : Charge.Separated (numbered e B f β j k x) :=
  (Charge.Separated.const (event_cont e B f)).mul (Pulse.sep e p j k x)

lemma compact_angle (d : NoSelf N) (p : 0 ≤ β) (j k : ℕ) (x : Base N) (t : ℝ) :
    (∫ b, numbered e B f β j k x (angle t) b ∂lawSample N) =
      markedTest B β j k n x f t := by
  let Hh (z : Ribbon N n × Line N) := numbered e B f β j k x (angle t) (assemble e z.1,z.2)
  have q : Continuous Hh :=
    ((numbered_sep e B f p j k x).cont _).comp
      (((assemble_cont e).comp continuous_fst).prodMk continuous_snd)
  have a (X : Rows (Links N) n) (V : Rows (Line N) n) (H : Line N) :
      Hh ((X,V),H) = watch (fun i => B.fn (f i)) X * (kernel (Bridge.rotate src dst) (bond β j) X (kick (pin x t)⁻¹ H V) *
        frozen β j k X V) := by
    have c : (Plane.links e (assemble e (X,V)),line e (assemble e (X,V))) = (X,V) :=
      Plane.restore e (X,V)
    simp only [Hh,numbered,event,history,watch,perturbed,block_angle e d,source,stream,
      (Prod.mk.inj c).1,(Prod.mk.inj c).2]
  have h := reblock e q
  have y (b : Sample N) : Hh ((source e b,stream e b),b.2) =
      numbered e B f β j k x (angle t) b := by
    change numbered e B f β j k x (angle t) (assemble e (slices e b.1),b.2) = _
    rw [Plane.rebuild]
  simp_rw [y,a] at h
  exact h.symm

#print axioms event_cont
#print axioms numbered_sep
#print axioms compact_angle

end Watch
end YMCS.Torus.WilsonLoop.Time
