import LatticeHold

/-!
# The final two changes of length in either order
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

lemma toll_pair (H ε : ℝ) :
    √((2*(2*H))*(4*ε)) + √((2*H)*(4*ε)) ≤ toll H ε := by
  unfold toll
  linarith [Real.sqrt_nonneg (H*(4*ε))]

theorem FaceBound.middle (f : FaceBound w l P r i a H) (h : StartBox w l P r H)
    (x : Span r i a) (y : Span r i b) (u : scale r i ≤ b) (v : scale r i ≤ c) :
    dist (valueAt w l P a b c) (valueAt w l P a (scale r i) (scale r i)) ≤ bill H 2 i := by
  have g := h.placed i
  have p := h.prefactor i
  have t := h.fee (span_base r i) x
  unfold FaceBound at f
  have d := f.right.flat_gap g.turn.turn t u (by linarith) base_front line_join.2
  have e := (f.right.flat_stretch (E:=fun T => Front T ∧ Flat 1 T) g.turn.turn t u
    (by linarith) (fun _ j => ⟨j.1,j.2,j.2.pair (by decide)⟩)).second
  rw [three_turns] at e
  have o := e.flat_gap g (h.fee x y) v (by linarith) base_front line_join
  change dist (valueAt w l (rotate (rotate P)) _ _ _)
    (valueAt w l (rotate (rotate P)) _ _ _) ≤ _ at d
  rw [value_turn,value_turn,value_turn,value_turn] at d
  exact (dist_triangle _ (valueAt w l P a b (scale r i)) _).trans
    ((add_le_add o d).trans (toll_pair _ _))

theorem FaceBound.end_side (f : FaceBound w l P r i a H) (h : StartBox w l P r H)
    (x : Span r i a) (z : Span r i c) (u : scale r i ≤ b) (v : scale r i ≤ c) :
    dist (valueAt w l P a b c) (valueAt w l P a (scale r i) (scale r i)) ≤ bill H 2 i := by
  have g := h.placed i
  have p := h.prefactor i
  have t := h.fee x (span_base r i)
  unfold FaceBound at f
  have d := f.flat_gap g t v (by linarith) base_front line_join.1
  have e := (f.flat_stretch (E:=fun T => Front T ∧ Flat 0 T) g t v
    (by linarith) (fun _ j => ⟨j.1,j.2,j.2.pair (by decide)⟩)).last
  have o := e.flat_gap g.turn.turn (h.fee z x) u (by linarith) base_front line_join
  change dist (valueAt w l (rotate (rotate P)) _ _ _)
    (valueAt w l (rotate (rotate P)) _ _ _) ≤ _ at o
  rw [value_turn,value_turn,value_turn,value_turn] at o
  exact (dist_triangle _ (valueAt w l P a (scale r i) c) _).trans
    ((add_le_add o d).trans (toll_pair _ _))

#print axioms toll_pair
#print axioms FaceBound.middle
#print axioms FaceBound.end_side

end YMCS.Marked.InfiniteBox.Discrete
