import LoopTimeChargeRear
/-!
# Temporal links as gradients with one holonomy seam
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

variable {G : Type} [Group G] {n : ℕ}

def edges (x : Fin (n+1) → G) (i : Fin n) := (x i.castSucc)⁻¹ * x i.succ

def between (h : Fin (n+1) → G) (g : G) : Fin (n+1) → G :=
  edges (Fin.snoc h (g*h 0))

lemma between_edge (h : Fin (n+1) → G) (g : G) (i : Fin n) :
    between h g i.castSucc = (h i.castSucc)⁻¹ * h i.succ := by
  simp [between,edges,← Fin.castSucc_succ]

lemma between_end (h : Fin (n+1) → G) (g : G) :
    between h g (Fin.last n) = (h (Fin.last n))⁻¹ * (g*h 0) := by
  simp [between,edges]

lemma edges_cons (a b : G) (y : Fin n → G) :
    edges (Fin.cons a (Fin.cons b y)) =
      Fin.cons (a⁻¹*b) (edges (Fin.cons b y)) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [edges]
  | succ i => simp [edges]

omit [Group G] in
lemma snoc_head (h : Fin (n+1) → G) (a : G) :
    (Fin.snoc h a : Fin (n+1+1) → G) 0 = h 0 := by
  exact Fin.snoc_castSucc (α:=fun _ => G) (p:=h) (x:=a) (i:=0)

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma edges_cont : Continuous (edges (n:=n) (G:=G)) := by
  unfold edges
  fun_prop

lemma between_cont : Continuous (fun z : G × (Fin (n+1) → G) => between z.2 z.1) :=
  edges_cont.comp (snoc_cont.comp (f:=fun z : G × (Fin (n+1) → G) =>
    (z.1*z.2 0,z.2)) (by fun_prop))

end Charge

#print axioms Charge.between_edge
#print axioms Charge.between_end
#print axioms Charge.edges_cons
#print axioms Charge.snoc_head
#print axioms Charge.edges_cont
#print axioms Charge.between_cont

end YMCS.Torus.WilsonLoop.Time
