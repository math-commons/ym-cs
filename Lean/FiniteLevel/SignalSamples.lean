import EvenLimits
/-!
# Explicit fixed physical samples for the signed mixed-clover pair and octet
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut
variable {l n : ℕ} {d : ℝ} {c : Free.Span}

abbrev corners := (univ : Finset Vertex)
abbrev slots := Fintype.card (↥corners × Fin 1)
def order := (Fintype.equivFin (↥corners × Fin 1)).symm

lemma eight : slots = 8 := by
  simp [slots,corners,Vertex,Axis]

def octetLabels (d : ℝ) : Fin slots → Torus.Label :=
  fun j => (probe01 d).labels (order j).2

def octetPoints (d : ℝ) (c : Free.Span) :=
  stencil (probe01 d) (Free.cube c) (InfiniteBox.index order)

def reflected (d : ℝ) := InfiniteBox.pair (probe01 d) (probe01 d)
def pairPoints (d : ℝ) (n : ℕ) :=
  location (reflected d) (periods (2*n) (2*n) (2*n))

lemma octet_ok (u : 0 < d) (w : d < c.size/2) : octetPoints d c ∈ separated slots := by
  have a : Function.Injective (InfiniteBox.index order) := fun _ _ e =>
    order.injective (Prod.ext (Subtype.ext (congrArg Prod.fst e))
      (congrArg (@Prod.snd Vertex (Fin 1)) e))
  exact stencil_ok ((fits01 u w).inside (valid01 u)) a

lemma pair_ok (u : 0 < d) (w : d < c.size/2) (b : c.size/2 < (2*n:ℕ)/ (3:ℝ)) :
    pairPoints d n ∈ separated 2 := by
  apply clear_mirror (valid01 u)
  have r : 0 < 2*n := by
    by_contra! a
    rw [Nat.eq_zero_of_le_zero a,Nat.cast_zero,zero_div] at b
    linarith
  exact ⟨r,fun j i => ⟨(fits01 u w j i).1, (fits01 u w j i).2.trans b⟩⟩

end CapSignal

#print axioms CapSignal.eight
#print axioms CapSignal.octet_ok
#print axioms CapSignal.pair_ok

end FiveBox
end YMCS.Marked.FiniteLevel
