import LatticeExtend

/-!
# Extend to any large rectangle with no parity restriction on the target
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
open XJ XJ.Match.Cross.Gram.Board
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

lemma width_double (r : ℕ) : width (r+1+r) = 2*width r := by
  unfold width LengthChange.side
  omega

lemma fits_base (r : ℕ) (s : 1 ≤ K) : fits r K (width r) :=
  ⟨le_rfl,le_mul_of_one_le_left (by positivity) s⟩

lemma fits_double (r : ℕ) : fits r 2 (width (r+1+r)) := by
  rw [width_double]
  exact ⟨by omega,by push_cast; exact le_rfl⟩

theorem Bounded.grow (h : Bounded w l P (width r) (width r) (width r) All H)
    (g : Placed P r) (e : Charge (beta 1 w.a) l r 2 ε) (u : 0 ≤ H) :
    Bounded w l P (width (r+1+r)) (width (r+1+r)) (width (r+1+r)) All (8*H) := by
  have o := fits_base r (by norm_num : (1:ℝ) ≤ 2)
  have p := fits_double r
  have x := h.cycle.double g.turn e o o u
  have y := x.cycle.double g.turn.turn e o p (by positivity)
  have z := y.cycle
  rw [three_turns] at z
  rw [show 8*H=2*(2*(2*H)) by ring]
  exact z.double g e p p (by positivity)

def toll (H ε : ℝ) := √(H*(4*ε)) + √((2*H)*(4*ε)) + √((2*(2*H))*(4*ε))

theorem Bounded.to_box (h : Bounded w l P (width r) (width r) (width r) All H)
    (g : Placed P r) (e : Charge (beta 1 w.a) l r K ε) (k : 1 ≤ K)
    (x : fits r K a) (y : fits r K b) (z : width r ≤ c) (u : 1 ≤ H) :
    dist (valueAt w l P a b c) (valueAt w l P (width r) (width r) (width r)) ≤ toll H ε := by
  have o := fits_base r k
  have v := zero_le_one.trans u
  have d₁ := h.cycle.gap g.turn e o o x.1 v base_front trivial
  have t₁ := (h.cycle.stretch (E:=Front) g.turn e o o x.1 u
    (fun _ j => ⟨j,trivial,trivial⟩)).first
  have d₂ := t₁.gap g.turn.turn e o x y.1 (by positivity) base_front line_join.2
  have t₂ := (t₁.stretch (E:=fun T => Front T ∧ Flat 1 T) g.turn.turn e o x y.1
    (by linarith) (fun _ j => ⟨j.1,j.2,j.2.pair (by decide)⟩)).second
  rw [three_turns] at t₂
  have d₃ := t₂.gap g e x y z (by positivity) base_front line_join
  change dist (valueAt w l (rotate P) _ _ _) (valueAt w l (rotate P) _ _ _) ≤ _ at d₁
  change dist (valueAt w l (rotate (rotate P)) _ _ _)
    (valueAt w l (rotate (rotate P)) _ _ _) ≤ _ at d₂
  rw [value_turn,value_turn] at d₁
  rw [value_turn,value_turn,value_turn,value_turn] at d₂
  exact (dist_triangle _ (valueAt w l P a b (width r)) _).trans
    ((add_le_add d₃ ((dist_triangle _ (valueAt w l P a (width r) (width r)) _).trans
      (add_le_add d₂ d₁))).trans_eq (by unfold toll;ring))

#print axioms width_double
#print axioms fits_base
#print axioms fits_double
#print axioms Bounded.grow
#print axioms Bounded.to_box

end YMCS.Marked.InfiniteBox.Discrete
