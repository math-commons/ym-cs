import FusionChange

/-!
# Normalized variance when a single period is extended
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

lemma slice_change (t : Front T) (h : 0 < c) (v : c ≤ d) (g : Safe P c w) (f : Safe P d w)
    (l : ℕ) (a b : ℕ) :
    ‖observation l P a b d T w - observation l P a b c T w‖^2 ≤
      (‖observation l P a b c (Board.join T T) w‖ - ‖observation l P a b c T w‖^2) *
        |BoxControl.quoted l a b c d w| := by
  have e (j) := f.top a b j
  unfold observation dim3
  unfold dim3 at e
  rw [← BoxControl.half_eq w h v] at e ⊢
  refine change_variance (a:=full w a) (b:=full w b) (r:=cut w c) (s:=cut w (2*d-c))
    (fun j => ⟨?_,?_,?_⟩) (g.margin a b) t w l P.labels
  · rfl
  · rfl
  exact (g.top a b j).trans (e j).symm

lemma twice_card (h : Front T) : (Board.join T T).card = T.card*2 := by
  rw [Board.join,card_union_of_disjoint (Board.disjoint h h),
    card_image_of_injective _ (flip_inj 2),mul_two]

def reading (l : ℕ) (P : Plan m) (a b c : ℕ) (H : ℝ) (T : Finset Vertex) (w : Mesh 1) :=
  H^T.card * ‖observation l P a b c T w‖

theorem relative_change (t : Front T) (h : 0 < c) (v : c ≤ d)
    (g : Safe P c w) (f : Safe P d w) (l a b : ℕ) (H : ℝ) :
    (reading l P a b d H T w - reading l P a b c H T w)^2 ≤
      (reading l P a b c H (Board.join T T) w - (reading l P a b c H T w)^2) *
        |BoxControl.quoted l a b c d w| := by
  have i := slice_change t h v g f l a b
  have j := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le
    (observation l P a b d T w) (observation l P a b c T w)) 2
  rw [sq_abs] at j
  unfold reading
  rw [← mul_sub,mul_pow,twice_card t,pow_mul,mul_pow,← mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left (j.trans i) (sq_nonneg _)

lemma relative_square (t : Front T) (g : Safe P c w) (l a b : ℕ) (H : ℝ) :
    (reading l P a b c H T w)^2 ≤ reading l P a b c H (Board.join T T) w := by
  have f : Front ∅ := by simp [Front]
  have e := cs (LengthChange.count (full w a) (full w b) (cut w c) (cut w c))
    (g.margin a b) t f w l P.labels
  have q : avg w l P.labels (nodes (dim3 w a b c) w P) ∅ = 1 := by
    unfold avg pack
    simp [normalized (held w)]
  erw [show Board.join T ∅ = T by simp [Board.join],
    show Board.join ∅ ∅ = ∅ by simp [Board.join],q,norm_one,mul_one] at e
  unfold reading
  rw [mul_pow,twice_card t,pow_mul]
  exact mul_le_mul_of_nonneg_left e (sq_nonneg _)

#print axioms slice_change
#print axioms twice_card
#print axioms relative_change
#print axioms relative_square

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
