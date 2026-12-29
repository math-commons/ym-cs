import LoopTimeHeal
/-!
# Separate integer representatives on every occurrence of an insertion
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

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

abbrev Clock (I : Type) := ℝ × (I → ℤ)
abbrev Script (I : Type) := Tape (Clock I)

def target (L : Script I) := retime Prod.fst L
def perform (L : Script I) (j : I) := retime (fun r => r.2 j) L

def Fits (G : Grid I) (f : Filter I) (L : Script I) :=
  ∀ x ∈ L, G.At f x.1.2 x.1.1

def InOrder (L : Script I) (j : I) := L.Pairwise (fun x y => x.1.2 j ≤ y.1.2 j)
def Ahead (L : Script I) (j : I) := ∀ x ∈ L, 0 ≤ x.1.2 j

def rebase (d : Clock I) (L : Script I) : Script I :=
  retime (fun r => (r.1 - d.1,fun j => r.2 j - d.2 j)) L

variable {L : Script I} {d : Clock I} {i : ℕ}

lemma Fits.head (h : G.Fits f ((d,i)::L)) : G.At f d.2 d.1 :=
  h _ List.mem_cons_self

lemma Fits.rebase (h : G.Fits f ((d,i)::L)) : G.Fits f (rebase d L) := by
  intro _ m
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
  exact (h x (List.mem_cons_of_mem _ k)).sub (Fits.head h)

lemma InOrder.rebase {j : I} (p : InOrder ((d,i)::L) j) : InOrder (rebase d L) j := by
  apply List.pairwise_map.mpr
  exact (List.pairwise_cons.mp p).2.imp fun h => sub_le_sub h (le_refl (d.2 j))

lemma InOrder.ahead {j : I} (p : InOrder ((d,i)::L) j) : Ahead (Grid.rebase d L) j := by
  intro _ m
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
  exact sub_nonneg.mpr ((List.pairwise_cons.mp p).1 x k)

lemma rebase_perform (d : Clock I) (L : Script I) (j : I) :
    move (d.2 j) (perform (rebase d L) j) = perform L j := by
  simp only [move,perform,rebase,retime_retime,sub_add_cancel]

lemma rebase_target (d : Clock I) (L : Script I) :
    move d.1 (target (rebase d L)) = target L := by
  simp only [move,target,rebase,retime_retime,sub_add_cancel]

lemma perform_cons (d : Clock I) (i : ℕ) (L : Script I) (j : I) :
    perform ((d,i)::L) j = move (d.2 j) (put i (perform (rebase d L) j)) := by
  change (d.2 j,i)::perform L j = (0+d.2 j,i)::move (d.2 j) (perform (rebase d L) j)
  rw [rebase_perform,zero_add]

lemma target_cons (d : Clock I) (i : ℕ) (L : Script I) :
    target ((d,i)::L) = move d.1 (put i (target (rebase d L))) := by
  change (d.1,i)::target L = (0+d.1,i)::move d.1 (target (rebase d L))
  rw [rebase_target,zero_add]

lemma rebase_length (d : Clock I) (L : Script I) : (rebase d L).length = L.length :=
  List.length_map _

end Grid

#print axioms Grid.Fits.head
#print axioms Grid.Fits.rebase
#print axioms Grid.InOrder.rebase
#print axioms Grid.InOrder.ahead
#print axioms Grid.rebase_perform
#print axioms Grid.rebase_target
#print axioms Grid.perform_cons
#print axioms Grid.target_cons
#print axioms Grid.rebase_length

end YMCS.Torus.WilsonLoop.Time
