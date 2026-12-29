import LatticeFrozen

/-!
# Iterating the marked estimates with one completed direction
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
open XJ hiding budget
open XJ.Match.Cross.Gram.Board
open XJ.Match hiding width
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram
open Shell.Unpaired hiding width
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {P : Pattern m} {Q E : Finset Vertex → Prop}

lemma Bounded.left (h : Bounded w l P a b c (Flat 1) H) :
    Bounded w l (rotate P) b c a (Flat 0) H :=
  h.turn fun T d => (flat_turn 0 T).mp d

lemma Bounded.right (h : Bounded w l P a b c (Flat 0) H) :
    Bounded w l (rotate (rotate P)) c a b (Flat 1) H :=
  (h.turn (E:=Front) fun T d => (flat_turn 2 T).mp d).first

lemma Bounded.last (h : Bounded w l P a b c (fun T => Front T ∧ Flat 0 T) H) :
    Bounded w l (rotate (rotate P)) c a b Line H := by
  refine (h.turn (E:=fun T => Front T ∧ Flat 1 T) ?_).second
  exact fun T d => ⟨(flat_turn 1 T).mp d.2,(flat_turn 2 T).mp d.1⟩

def FaceBound (w : Mesh 1) (l : ℕ) (P : Pattern m) (r i a : ℕ) (H : ℝ) :=
  Bounded w l P a (scale r i) (scale r i) (Flat 0) (2*(8^i*H))

theorem StartBox.hold (h : StartBox w l P r H) (u : scale r i ≤ a) :
    FaceBound w l P r i a H := by
  have d := h.fee (span_base r i) (span_base r i)
  have v := (((h.propagate i).cycle.flat_stretch (E:=Front) (h.placed i).turn d u
    (h.prefactor i) (fun _ j => ⟨j,trivial,trivial⟩)).first).left
  rw [three_turns] at v
  exact v

theorem FaceBound.grow (f : FaceBound w l P r i a H) (h : StartBox w l P r H)
    (x : Span r i a) : FaceBound w l P r (i+1) a H := by
  have u := h.placed i
  have p := zero_le_one.trans (h.prefactor i)
  unfold FaceBound at f ⊢
  have z := f.right.flat_double u.turn.turn (h.fee (span_base r i) x) (by positivity) (by decide)
  have b := z.left
  rw [three_turns,← height_step] at b
  have y := b.flat_double u (h.fee x (span_double r i)) (by positivity) (by decide)
  rw [← height_step] at y
  intro T d
  exact (y T d).trans (by rw [pow_succ'];linarith)

theorem StartBox.held (h : StartBox w l P r H) (u : scale r i ≤ a) (x : Span r i a)
    (q : i ≤ j) : FaceBound w l P r j a H := by
  induction j, q using Nat.le_induction with
  | base => exact h.hold u
  | succ j e ih => exact ih.grow h (x.later e)

#print axioms Bounded.left
#print axioms Bounded.right
#print axioms Bounded.last
#print axioms StartBox.hold
#print axioms FaceBound.grow
#print axioms StartBox.held

end YMCS.Marked.InfiniteBox.Discrete
