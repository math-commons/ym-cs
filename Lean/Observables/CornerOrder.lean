import CornerSigned

/-!
# Move a general cell to the transfer direction by a proper cyclic rotation
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}

def rename (P : Rigid.Order) (f : Input → ℂ) := f ∘ rewire P

def Proper (P : Rigid.Order) :=
  ∀ (β : ℝ) (l : ℕ) (N : Shape) (f : Input → ℂ), Continuous f →
    value β l (N ∘ P) f = value β l N (rename P f)

lemma rename_cont (h : Continuous f) (P : Rigid.Order) : Continuous (rename P f) :=
  h.comp (by unfold rewire; fun_prop)

lemma Local.rename (h : Local r d f) (P : Rigid.Order) :
    Local r (P d) (Corner.rename P f) := by
  intro U V a
  apply h
  intro x i s t
  apply a
  · simpa using s
  · simpa using t

lemma rename_tile (P : Rigid.Order) (r i : ℕ) (d : Axis) (f : Input → ℂ) :
    rename P (tile r d i f) = tile r (P d) i (rename P f) := by
  funext U
  simp only [rename,Function.comp_apply,tile,view_wire]

lemma cyclic : Proper cyc := by
  intro β l N f h
  rw [value,value,same_expectation (axis_law (N:=N) cyc) (fun U => density_cycle U β l) (fun U => f (input U))
    (h.comp input_cont)]
  simp only [input_turn,rename,Function.comp_apply]

lemma proper_mul {Q : Rigid.Order} (a : Proper P) (b : Proper Q) : Proper (P*Q) := by
  intro β l N f h
  rw [show N ∘ ⇑(P*Q) = (N ∘ P) ∘ Q from rfl,b _ _ _ _ h,a _ _ _ _ (rename_cont h _)]
  have t (U : Input) : rewire Q (rewire P U) = rewire (P*Q) U := by
    funext x
    rfl
  simp only [rename,Function.comp_def,t]

lemma point (d : Axis) : ∃ P, Proper P ∧ P d = 2 := by
  fin_cases d
  · exact ⟨cyc*cyc,proper_mul cyclic cyclic,by decide⟩
  · exact ⟨cyc,cyclic,by decide⟩
  exact ⟨cyc*(cyc*cyc),proper_mul cyclic (proper_mul cyclic cyclic),by decide⟩

#print axioms rename_cont
#print axioms Local.rename
#print axioms rename_tile
#print axioms cyclic
#print axioms proper_mul
#print axioms point

end YMCS.Marked.Corner
