import CloverShellLayoutRow
/-! Natural-coordinate translations of local probes. Their support is preserved in the transverse directions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {S A : Finset (Fin n)} {u : Fin n → Probe} {z : Fin n → ℝ} {x : Fin n → ℕ}
variable {e : Axis} {π : Perm}

def travel (a : Index) (U : Input) : Input := fun z => U (a + z.1,z.2)

def carried (a : Index) (f : Probe) : Probe :=
  f.pull (p:=travel a) (by unfold travel; fun_prop)

lemma joined (a b : Index) (g : Probe) :
    carried a (carried b g) = carried (a+b) g := by
  apply same
  intro U
  have w : travel b (travel a U) = travel (a+b) U := by
    funext z; simp only [travel,add_assoc]
  exact congrArg g.f w

lemma carry_block {a : Index} (h : block r e f) (l : a e+r ≤ s) :
    block s e (carried a f) := by
  intro U V b
  refine h (travel a U) (travel a V) fun z j p q => b (a+z) j ?_ ?_
  · simp only [Pi.add_apply]; omega
  intro v
  simp only [Pi.add_apply]
  have := q v
  omega

def walk (e : Axis) (m : ℕ) (f : Probe) := carried (Pi.single e m) f

lemma side {d : Axis} (l : d ≠ e) (m : ℕ) (a : block r d f) :
    block r d (walk e m f) := carry_block a (by simp [l])

lemma walk_step (h : π e = 2) (m : ℕ) (g : Probe) :
    relabel π (walk e m g) = moveBy m (relabel π g) := by
  apply same
  intro U
  have z : travel (Pi.single e m) (rewire π U) = rewire π (later m U) := by
    funext a
    simp only [rewire,travel,later]
    refine congrArg (fun x => U (x,π a.2)) ?_
    funext d
    by_cases q : d = 2
    · subst d; simp [advance,← h]
    have b : π.symm d ≠ e := by simpa [Equiv.symm_apply_eq,h] using q
    simp [advance,q,b]
  exact congrArg g.f z

end Unpaired

end YMCS.Marked.Shell
end
