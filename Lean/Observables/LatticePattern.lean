import LatticeFront

/-!
# Integer placements and cyclic transport on a common lattice spacing
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Discrete
open Padding
open Five.Exterior.Slab.AlongTime.Lattice (Ready Charge width height height_step width_height fits allowance allowance_pos budget budget_decay)
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}

structure Pattern (m : ℕ) where
  labels : Fin m → Label
  pts : Fin m → Axis → ℕ

variable {P : Pattern m}

def rotate (P : Pattern m) : Pattern m :=
  ⟨backLabel ∘ P.labels,fun j i => P.pts j (cyc i)⟩

lemma three_turns (P : Pattern m) : rotate (rotate (rotate P)) = P := by
  have z : (backLabel ∘ (backLabel ∘ (backLabel ∘ P.labels))) = P.labels :=
    funext fun j => (by have : ∀ v : Label, backLabel (backLabel (backLabel v)) = v := by decide
                        exact this (P.labels j))
  have y : (fun j i => P.pts j (cyc (cyc (cyc i)))) = P.pts := by
    funext j i;fin_cases i <;> rfl
  simp only [rotate,z,y]

def embed (N : Shape) (P : Pattern m) : Fin m → Site N :=
  fun j i => (P.pts j i : ℕ)

def readAt (w : Mesh 1) (l : ℕ) (P : Pattern m) (a b c : ℕ) (T : Finset Vertex) :=
  avg w l P.labels (embed (dim c a b) P) T

def valueAt (w : Mesh 1) (l : ℕ) (P : Pattern m) (a b c : ℕ) :=
  readAt w l P a b c {base}

lemma read_turn (w : Mesh 1) (l : ℕ) (P : Pattern m) (a b c : ℕ) (T : Finset Vertex) :
    readAt w l (rotate P) b c a (T.image Board.turn) = readAt w l P a b c T := by
  have h : dim a b c = (dim c a b) ∘ cyc := by funext j;fin_cases j <;> rfl
  unfold readAt
  rw [h]
  exact rotate_avg w l P.labels (embed (dim c a b) P) T

lemma value_turn (w : Mesh 1) (l : ℕ) (P : Pattern m) (a b c : ℕ) :
    valueAt w l (rotate P) b c a = valueAt w l P a b c := by
  have e := read_turn w l P a b c {base}
  rw [image_singleton,show Board.turn base = base from rfl] at e
  exact e

def Placed (P : Pattern m) (r : ℕ) :=
  ∀ j i, 2 ≤ P.pts j i ∧ P.pts j i+2 < r

lemma Placed.turn (h : Placed P r) : Placed (rotate P) r := fun j i => h j (cyc i)

lemma Placed.extend (h : Placed P r) (u : r ≤ s) : Placed P s :=
  fun j i => ⟨(h j i).1,(h j i).2.trans_le u⟩

lemma Placed.last (h : Placed P r) (a b s : ℕ) (j : Fin m) :
    (embed (rect a b r s) P j 2).val = P.pts j 2 := by
  apply ZMod.val_natCast_of_lt
  rw [LengthChange.count]
  have := h j 2
  omega

lemma Placed.margin (h : Placed P r) (a b : ℕ) (j : Fin m) :
    margin r 2 (embed (rect a b r r) P j) := by
  unfold LinkRP.margin
  rw [h.last]
  exact h j 2

#print axioms three_turns
#print axioms read_turn
#print axioms value_turn
#print axioms Placed.turn
#print axioms Placed.extend
#print axioms Placed.last
#print axioms Placed.margin

end YMCS.Marked.InfiniteBox.Discrete
