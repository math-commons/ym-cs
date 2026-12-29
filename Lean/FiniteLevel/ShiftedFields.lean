import ColourShift
/-!
# Simultaneous translation of spatial and temporal links
The translations are ordinary permutations on periodic spatial sections.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Board
open Matrix MeasureTheory WilsonSlice Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J]
open Transport
variable {d : Steps S} {p : Equiv.Perm S}

def Admits (d : Steps S) (p : Equiv.Perm S) :=
  ∀ i x, p (d i x) = d i (p x)

def edges (p : Equiv.Perm S) : Equiv.Perm (Edge S) :=
  p.prodCongr (Equiv.refl _)

def pull (p : Equiv.Perm S) (X : Links S) : Links S :=
  X ∘ edges p

def line (p : Equiv.Perm S) (v : Line S) : Line S := v ∘ p

omit [Fintype S] [DecidableEq S] in
lemma pull_cont (p : Equiv.Perm S) : Continuous (pull p) :=
  continuous_pi fun i => continuous_apply (edges p i)

omit [DecidableEq S] in
lemma pull_law (p : Equiv.Perm S) : MeasurePreserving (pull p) (sides S) (sides S) := by
  refine preserve (pull_cont p) rfl (fun _ _ => rfl) ?_
  exact fun Y => ⟨Y ∘ (edges p).symm,by ext i; simp [pull]⟩

omit [DecidableEq S] in
lemma line_law (p : Equiv.Perm S) : MeasurePreserving (line p) (upright S) (upright S) := by
  have c : Continuous (line p) := continuous_pi fun x => continuous_apply (p x)
  refine preserve c rfl (fun _ _ => rfl) ?_
  exact fun Y => ⟨Y ∘ p.symm,by ext i; simp [line]⟩

lemma Admits.moves (h : Admits d p) (X : Links S) (i : Fin 2) :
    Carries (perm p) (hop d X i) (hop d (pull p X) i) := by
  apply perm_carry
  rintro ⟨a,x⟩ ⟨b,y⟩
  have e : d i (p x) = p y ↔ d i x = y := by rw [← h,p.injective.eq_iff]
  change (if d i x = y then 1 * (X (p x,i)).val a b else 0) =
    if d i (p x) = p y then 1 * (X (p x,i)).val a b else 0
  simp only [e]

lemma colour_move (p : Equiv.Perm S) (v : Line S) :
    Carries (perm p) (colour v) (colour (line p v)) := by
  apply perm_carry
  rintro ⟨a,x⟩ ⟨b,y⟩
  simp [colour,coord,blockDiagonal_apply,line]

lemma Admits.spin (h : Admits d p) (X : Links S) :
    slice d (pull p X) * turn (perm p)ᴴ = turn (perm p)ᴴ * slice d X :=
  two_hops (h.moves X 0) (h.moves X 1) (perm_special p)
    (hop_unitary d X 0) (hop_unitary d _ 0) (hop_unitary d X 1) (hop_unitary d _ 1)

lemma colour_rotate (p : Equiv.Perm S) (v : Line S) :
    turn (colour (line p v)) * turn (perm p)ᴴ = turn (perm p)ᴴ * turn (colour v) := by
  have e := (colour_move p v).star (perm_special p)
  unfold Carries at e
  rw [← turn_multiply,← turn_multiply]
  exact congrArg turn (show (perm p)ᴴ * colour (line p v) = colour v * (perm p)ᴴ from by
    have b := congrArg Matrix.conjTranspose (show (colour (line p v))ᴴ * perm p =
      perm p * (colour v)ᴴ from e)
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using b)

end Board

#print axioms Board.pull_cont
#print axioms Board.pull_law
#print axioms Board.line_law
#print axioms Board.Admits.moves
#print axioms Board.colour_move
#print axioms Board.Admits.spin
#print axioms Board.colour_rotate

end FiveBox
end YMCS.Marked.FiniteLevel
