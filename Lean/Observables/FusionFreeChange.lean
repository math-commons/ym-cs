import FusionPad

/-!
# Variance comparison at a real pair of lengths
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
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
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

variable {a b c d : Span}

lemma free_slice_change (t : Front T) (e₀ : d.edge w = c.edge w + 1 + pad c d w) (g : Ready P c w) (f : Ready P d w)
    (l : ℕ) (a b : Span) :
    ‖free_observation l P a b d T w - free_observation l P a b c T w‖^2 ≤
      (‖free_observation l P a b c (Board.join T T) w‖ - ‖free_observation l P a b c T w‖^2) *
        |free_price l a b c d w| := by
  have e (j) := f.top a b j
  unfold free_observation free_dim3
  unfold free_dim3 at e
  rw [far_eq e₀] at e ⊢
  refine change_variance (a:=slots a.edge w) (b:=slots b.edge w) (r:=c.edge w) (s:=far c d w)
    (fun j => ⟨?_,?_,?_⟩) (g.margin a b) t w l P.labels
  · rfl
  · rfl
  exact (g.top a b j).trans (e j).symm

def free_reading (l : ℕ) (P : Plan m) (a b c : Span) (H : ℝ) (T : Finset Vertex) (w : Mesh 1) :=
  H^T.card * ‖free_observation l P a b c T w‖

theorem free_relative_change (t : Front T) (e₀ : d.edge w = c.edge w + 1 + pad c d w)
    (g : Ready P c w) (f : Ready P d w) (l : ℕ) (a b : Span) (H : ℝ) :
    (free_reading l P a b d H T w - free_reading l P a b c H T w)^2 ≤
      (free_reading l P a b c H (Board.join T T) w - (free_reading l P a b c H T w)^2) *
        |free_price l a b c d w| := by
  have i := free_slice_change t e₀ g f l a b
  have j := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le
    (free_observation l P a b d T w) (free_observation l P a b c T w)) 2
  rw [sq_abs] at j
  unfold free_reading
  rw [← mul_sub,mul_pow,twice_card t,pow_mul,mul_pow,← mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left (j.trans i) (sq_nonneg _)

lemma free_relative_square (t : Front T) (g : Ready P c w) (l : ℕ) (a b : Span) (H : ℝ) :
    (free_reading l P a b c H T w)^2 ≤ free_reading l P a b c H (Board.join T T) w := by
  have f : Front ∅ := by simp [Front]
  have e := cs (LengthChange.count (slots a.edge w) (slots b.edge w) (c.edge w) (c.edge w))
    (g.margin a b) t f w l P.labels
  have q : avg w l P.labels (nodes (free_dim3 w a b c) w P) ∅ = 1 := by
    unfold avg pack
    simp [normalized (held w)]
  erw [show Board.join T ∅ = T by simp [Board.join],
    show Board.join ∅ ∅ = ∅ by simp [Board.join],q,norm_one,mul_one] at e
  unfold free_reading
  rw [mul_pow,twice_card t,pow_mul]
  exact mul_le_mul_of_nonneg_left e (sq_nonneg _)

def free_value (l : ℕ) (A : ι → Plan m) (a b c : Span) (D : ι → ℝ) (s : ι × Mesh 1) :=
  (D s.1 : ℂ) * free_observation l (A s.1) a b c {base} s.2

lemma free_scaled_change (e₀ : d.edge w = c.edge w + 1 + pad c d w) (g : Ready P c w) (f : Ready P d w)
    (l : ℕ) (a b : Span) (H : ℝ) :
    ‖(H:ℂ)*free_observation l P a b d {base} w - (H:ℂ)*free_observation l P a b c {base} w‖^2 ≤
      (free_reading l P a b c H (Board.join {base} {base}) w - (free_reading l P a b c H {base} w)^2) *
        |free_price l a b c d w| := by
  have i := free_slice_change base_front e₀ g f l a b
  unfold free_reading
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    twice_card base_front,pow_mul,card_singleton,pow_one,mul_pow,
    ← mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left i (sq_nonneg _)

#print axioms free_slice_change
#print axioms free_relative_change
#print axioms free_relative_square
#print axioms free_scaled_change

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
