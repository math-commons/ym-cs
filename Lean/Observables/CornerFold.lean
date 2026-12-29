import CornerFill

/-!
# Reduce each multiplicity to one reflected pair without a transverse loss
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
variable {R U : Axis → ℕ}

lemma swap (p : d ≠ e) (R U : Axis → ℕ) (f : Input → ℂ) :
    copy R U d (copy R U e f) = copy R U e (copy R U d f) :=
  tile_commute p _ _ _ _ f

lemma permute (q : d ≠ o) (m : e ≠ o) (R U : Axis → ℕ) (f : Input → ℂ) :
    fill R U d e o f = fill R U o d e f := by
  rw [fill,fill,swap m.symm,swap q.symm]

lemma edge_update (R U : Axis → ℕ) (o : Axis) :
    edge R (Function.update U o 1) = Function.update (edge R U) o (Chart.span (R o) 1) := by
  funext a
  by_cases h : a=o
  · subst a; simp [edge]
  simp [edge,h]

lemma collapse (v : 0 ≤ β) (l : ℕ) (q : d ≠ o) (m : e ≠ o)
    (w : Continuous f) (z : ∀ a, Local (R a) a f) (u : 0 < U o) :
    total β l (edge R U) (fill R U d e o f) ≤
      total β l (edge R (Function.update U o 1)) (fill R (Function.update U o 1) d e o f)^(U o) := by
  have a := ((z o).tile_other q (R d) (U d)).tile_other m (R e) (U e)
  have g := fold v l (edge R U) a (tile_cont (tile_cont w ..) ..) u
  rw [show Function.update (edge R U) o (Chart.span (R o) (U o)) = edge R U from
    Function.update_eq_self o _] at g
  rw [edge_update,fill,fill]
  simp only [copy,Function.update_self,Function.update_of_ne m,Function.update_of_ne q]
  exact g

lemma all_one (p : d ≠ e) (q : d ≠ o) (m : e ≠ o) (U : Axis → ℕ) :
    Function.update (Function.update (Function.update U o 1) e 1) d 1 = fun _ => 1 := by
  funext a
  rcases order p q m a with rfl|rfl|rfl
  · exact Function.update_self ..
  · rw [Function.update_of_ne p.symm,Function.update_self]
  rw [Function.update_of_ne q.symm,Function.update_of_ne m.symm,Function.update_self]

#print axioms swap
#print axioms permute
#print axioms edge_update
#print axioms collapse
#print axioms all_one

end YMCS.Marked.Corner
