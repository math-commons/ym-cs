import ElementaryTwo

/-!
# Position independence of one-point vectors forces free movement on exposed faces
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {Q : Period → Period → Prop} {i₀ : Fin (n+1)} {P₀ : Plan (n+1)}
variable {V₀ W₀ : Locations (n+1)} {s₀ : ℝ}

lemma Quiet.same (h : Quiet l) (g : Theory l A φ) (s : Scalar l r) (p : Label)
    (a : 0 < u 2) (b : 0 < v 2) (e : u 2 = v 2) :
    φ (point p u a) = φ (point p v b) := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [_root_.inner_sub_left,_root_.inner_sub_right,_root_.inner_sub_right,g.products.inner,g.products.inner,
    g.products.inner,g.products.inner,h.kernel_point g s p a a a b rfl e,
    h.kernel_point g s p b a b b rfl e,sub_self]

lemma Quiet.common (h : Quiet l) (g : Theory l A φ) (s : Scalar l r) (p : Label)
    (a : 0 < u 2) (b : 0 < v 2) : φ (point p u a) = φ (point p v b) := by
  have y : 0 < clock (u 2) 2 := by rwa [clock_two]
  have z : 0 < clock (v 2) 2 := by rwa [clock_two]
  rw [h.same g s p a y (clock_two _).symm,h.same g s p b z (clock_two _).symm]
  exact h.parallel g p y z (fun k e => by simp [clock,e])

theorem Quiet.free (h : Quiet l) (g : Theory l A φ) (s : Scalar l r) : Free l 2 := by
  intro m p
  exact slide_of_equal (Q:=fun _ _ => True) g
    (fun q _ _ _ a b _ => h.common g s q (mirror_pos a) (mirror_pos b)) p

lemma Quiet.free_zero (h : Quiet l) (g : Theory l A φ) (s : Scalar l r) : Free l 0 := by
  intro m p
  exact Free.rotate (k:=2) (h.free g s) p

#print axioms Quiet.same
#print axioms Quiet.common
#print axioms Quiet.free
#print axioms Quiet.free_zero

end YMCS.Marked.InfiniteBox.Elementary
