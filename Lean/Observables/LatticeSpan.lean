import LatticeFlat

/-!
# Price and variance bounds when a transverse side is shorter than the current scale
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

open Five.Exterior.Slab.AlongTime.Lattice (error_nn factor_eq price_eq price_abs)
open Five (exp_estimate)

def Span (r i a : ℕ) := width r ≤ a ∧ a ≤ 2*scale r i

structure Fee (w : Mesh 1) (l r a b : ℕ) (ε : ℝ) : Prop where
  small : ε ≤ 1/4
  toll : Padding.factor (beta 1 w.a) l a b r r (r+1+r) ≤ 2
  change : ∀ s, r ≤ s → |LengthChange.price (beta 1 w.a) l a b r s| ≤ 4*ε

theorem StartBox.fee (h : StartBox w l P r H) (x : Span r i a) (y : Span r i b) :
    Fee w l (height r i) a b (budget 2 i) := by
  let t := height r i
  have p := h.scalar.1
  have q := budget_two i
  have d (n) (u : width t ≤ n) :
      Five.Exterior.Slab.AlongTime.Lattice.error (beta 1 w.a) l n a b ∈ Set.Icc 0 (budget 2 i) := by
    have z := x.2
    have e := y.2
    rw [scale_eq] at z e
    rw [show width t = scale r i from rfl,scale_eq] at u
    exact h.scalar.rectangle x.1 y.1 u z e
  have o := d _ le_rfl
  refine ⟨q,?_,fun s u => ?_⟩
  · rw [factor_eq p]
    have j := error_nn p (show 2 ≤ width (t+1+t) by unfold width LengthChange.side;omega) l a b
    refine le_trans (exp_le_exp.mpr ?_)
      ((exp_estimate (by norm_num : (0:ℝ) ≤ 1/2) le_rfl).trans (by norm_num))
    change 2 * Five.Exterior.Slab.AlongTime.Lattice.error (beta 1 w.a) l (width t) a b -
      Five.Exterior.Slab.AlongTime.Lattice.error (beta 1 w.a) l (width (t+1+t)) a b ≤ _
    linarith [o.2]
  rw [price_eq p]
  change t ≤ s at u
  exact price_abs _ _ _ q o (d _ (by unfold width LengthChange.side;omega))
    (d _ (by unfold width LengthChange.side;omega))

lemma span_base (r i : ℕ) : Span r i (scale r i) := by
  exact ⟨by rw [scale_eq]; exact Nat.le_mul_of_pos_left _ (by positivity),by omega⟩

lemma span_double (r i : ℕ) : Span r i (scale r (i+1)) := by
  rw [scale_double]
  exact ⟨(span_base r i).1.trans (by omega),le_rfl⟩

lemma Span.later (h : Span r i a) (q : i ≤ j) : Span r j a :=
  ⟨h.1,h.2.trans (Nat.mul_le_mul_left 2 (scale_mono r q))⟩

#print axioms StartBox.fee
#print axioms span_base
#print axioms span_double
#print axioms Span.later

end YMCS.Marked.InfiniteBox.Discrete
