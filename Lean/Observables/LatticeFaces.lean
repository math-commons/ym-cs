import LatticePattern

/-!
# After extending one axis only the remaining reflections are needed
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
variable {P : Pattern m} {Q E : Finset Vertex → Prop}

def Bounded (w : Mesh 1) (l : ℕ) (P : Pattern m) (a b c : ℕ)
    (Q : Finset Vertex → Prop) (H : ℝ) :=
  ∀ T, Q T → ‖readAt w l P a b c T‖ ≤ H

def All (_ : Finset Vertex) := True
def Flat (i : Axis) (T : Finset Vertex) := ∀ v ∈ T, v i = false
def Line (T : Finset Vertex) := Flat 0 T ∧ Flat 1 T

lemma Flat.pair {i : Axis} (u : i ≠ 2) (h : Flat i T) : Flat i (Board.join T T) := by
  intro v e
  obtain a|a := mem_union.mp e
  · exact h v a
  obtain ⟨y,b,rfl⟩ := mem_image.mp a
  simp only [Board.flip,u,if_false,h y b]

lemma flat_turn (i : Axis) (T : Finset Vertex) :
    Flat i (T.image Board.turn) ↔ Flat (cyc i) T := by
  constructor
  · exact fun h v a => h _ (mem_image_of_mem Board.turn a)
  intro h v a
  obtain ⟨y,b,rfl⟩ := mem_image.mp a
  exact h y b

lemma Bounded.turn (h : Bounded w l P a b c Q H)
    (v : ∀ T, E (T.image Board.turn) → Q T) :
    Bounded w l (rotate P) b c a E H := by
  intro T e
  obtain ⟨R,rfl⟩ := (Finite.injective_iff_surjective.mp
    (show Function.Injective (image Board.turn : Finset Vertex → Finset Vertex) from
      image_injective turn_inj)) T
  rw [read_turn]
  exact h R (v _ e)

lemma Bounded.cycle (h : Bounded w l P a b c All H) :
    Bounded w l (rotate P) b c a All H := h.turn fun _ _ => trivial

lemma Bounded.first (h : Bounded w l P a b c Front H) :
    Bounded w l (rotate P) b c a (Flat 1) H :=
  h.turn fun T e => (flat_turn 1 T).mp e

lemma Bounded.second (h : Bounded w l P a b c (fun T => Front T ∧ Flat 1 T) H) :
    Bounded w l (rotate P) b c a Line H :=
  h.turn fun T e => ⟨(flat_turn 1 T).mp e.2,(flat_turn 0 T).mp e.1⟩

lemma line_base : Line {base} := by simp [Line,Flat,base]

lemma line_join : Line (Board.join {base} {base}) :=
  ⟨line_base.1.pair (by decide),line_base.2.pair (by decide)⟩

#print axioms Flat.pair
#print axioms flat_turn
#print axioms Bounded.turn
#print axioms Bounded.cycle
#print axioms Bounded.first
#print axioms Bounded.second
#print axioms line_base
#print axioms line_join

end YMCS.Marked.InfiniteBox.Discrete
