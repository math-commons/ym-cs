import SlabPadFrame

/-!
# Growing three sides of a box from the same shorter cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}
variable {x : Site N} {z : ℂ}
open XJ.Match.Cross.Gram
variable {X : Site (rect a b r r)} {Y : Site (rect a b t t)}
open BoxControl Shell.Unpaired
open Chart (dim)
variable {c d : ℕ} {w : Mesh 1} {f e : Axis}

def toll (l a b c d : ℕ) (w : Mesh 1) :=
  factor (beta 1 w.a) l (full w a) (full w b) (cut w c) (cut w (d-c)) (cut w d)

lemma cut_sum (w : Mesh 1) (p : 0 < c) (q : c < d) :
    cut w d = cut w c + 1 + cut w (d-c) := by
  have h := cut_eq w (show 0 < d-c by omega)
  have z := cut_eq w (show 0 < d by omega)
  have y := cut_eq w p
  rw [Nat.mul_sub] at h
  have := Nat.mul_le_mul_left (unit w) q.le
  omega

lemma Panel.grow (u : 15 ≤ unit w) (p : 0 ≤ H) (q : 1 ≤ K)
    (g : 4 ≤ c) (v : c < d) (h : Panel w l a b c H) (f : toll l a b c d w ≤ K^2) :
    Panel w l a b d (loss K * H) := by
  have z : 0 ≤ beta 1 w.a := by have := w.pos;unfold beta;positivity
  intro i e
  refine extend z (cut_sum w (by omega : 0 < c) v) ?_
    (anchor_margin (full w a) (full w b) g u e) (h i e) p q f
  exact ⟨rfl,rfl,(anchor_top _ _ g w e).trans (anchor_top _ _ (by omega : 4 ≤ d) w e).symm⟩

def Bounded (l a b c : ℕ) (H : ℝ) := ∀ᶠ w in BoxControl.fine, Panel w l a b c H

lemma Bounded.mono (h : Bounded l a b c H) (p : 0 ≤ H) (q : H ≤ K) :
    Bounded l a b c K := by
  filter_upwards [h] with w y
  exact fun i e T => (y i e T).trans (pow_le_pow_left₀ p q _)

theorem triple (p : 0 ≤ H) (q : 1 ≤ K) (g : 4 ≤ d)
    (x : d < a) (y : d < b) (z : d < c) (h : Bounded l d d d H)
    (f₁ : ∀ᶠ w in BoxControl.fine, toll l d d d a w ≤ K^2)
    (f₂ : ∀ᶠ w in BoxControl.fine, toll l d a d b w ≤ K^2)
    (f₃ : ∀ᶠ w in BoxControl.fine, toll l a b d c w ≤ K^2) :
    Bounded l a b c ((loss K)^3*H) := by
  filter_upwards [enough_sites,h,f₁,f₂,f₃] with w u y₀ v₁ v₂ v₃
  have r := loss_pos q
  have y₁ := (y₀.grow u p q g x v₁).cycle (by omega) (by omega) (by omega)
  have y₂ := (y₁.grow u (by positivity) q g y v₂).cycle (by omega) (by omega) (by omega)
  rw [show loss K ^ 3 * H = loss K * (loss K * (loss K * H)) by ring]
  exact y₂.grow u (by positivity) q g z v₃

#print axioms cut_sum
#print axioms Panel.grow
#print axioms Bounded.mono
#print axioms triple

end YMCS.Marked.Padding
