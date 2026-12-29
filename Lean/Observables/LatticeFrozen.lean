import LatticeSpan

/-!
# Changing and doubling a side on a fixed face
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
variable {N₀ : Shape} {x₀ : Fin m → Site N₀} {v : Axis}
variable {B : Fin m → Site (rect a b t t)}

lemma Bounded.flat_gap (h : Bounded w l P a b (width r) Q H)
    (g : Placed P r) (e : Fee w l r a b ε)
    (v : width r ≤ c) (p : 0 ≤ H) (f : Front T) (d : Q (Board.join T T)) :
    dist (readAt w l P a b c T) (readAt w l P a b (width r) T) ≤ √(H * (4*ε)) := by
  obtain ⟨s,u,rfl⟩ : ∃ s, r ≤ s ∧ c = r+1+s+1 := by
    unfold width LengthChange.side at v
    exact ⟨c-r-2,by omega,by omega⟩
  have y (k) : LengthChange.Match (embed (rect a b r r) P k) (embed (rect a b r s) P k) :=
    ⟨rfl,rfl,(g.last a b r k).trans (g.last a b s k).symm⟩
  exact Real.le_sqrt_of_sq_le ((change_front y (g.margin a b) f (h _ d)).trans
    (mul_le_mul_of_nonneg_left (e.change s u) p))

lemma Bounded.flat_stretch (h : Bounded w l P a b (width r) Q H)
    (g : Placed P r) (e : Fee w l r a b ε)
    (v : width r ≤ c) (p : 1 ≤ H)
    (u : ∀ T, E T → Front T ∧ Q T ∧ Q (Board.join T T)) :
    Bounded w l P a b c E (2*H) := by
  intro T d
  obtain ⟨f,t,r'⟩ := u T d
  have v₀ := h.flat_gap g e v (zero_le_one.trans p) f r'
  have v₁ : √(H*(4*ε)) ≤ H := (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith [e.small]⟩
  rw [← dist_zero_right]
  refine (dist_triangle _ (readAt w l P a b (width r) T) _).trans ?_
  rw [dist_zero_right,two_mul]
  exact add_le_add (v₀.trans v₁) (h _ t)

lemma Bounded.flat_double (h : Bounded w l P a b (width r) (Flat v) H)
    (g : Placed P r) (e : Fee w l r a b ε)
    (p : 0 ≤ H) (u : v ≠ 2) :
    Bounded w l P a b (width (r+1+r)) (Flat v) (2*H) := by
  have y (k) : Together (embed (rect a b r r) P k) (embed (rect a b (r+1+r) (r+1+r)) P k) :=
    ⟨rfl,rfl,(g.last a b r k).trans ((g.extend (by omega : r ≤ r+1+r)).last a b _ k).symm⟩
  intro T z
  have d : ∀ T, Flat v T → ‖avg w l P.labels (embed (rect a b r r) P) T‖ ≤ H := h
  exact (z.pad u (s:=r) rfl y (g.margin a b) p d).trans
    (mul_le_mul_of_nonneg_right e.toll p)

#print axioms Bounded.flat_gap
#print axioms Bounded.flat_stretch
#print axioms Bounded.flat_double

end YMCS.Marked.InfiniteBox.Discrete
