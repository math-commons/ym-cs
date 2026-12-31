import GreenDecay
/-!
# Telescoping on shortest walks in the folded periodic metric
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}
open YMCS.Curvature.Block.Wilson.Differences (extent extent_cost extent_zero)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail

open YMCS.Ward.Path (offset walk first second finish)

inductive Steps (x : Point m) : Point m → ℕ → Prop
  | stay : Steps x x 0
  | next {y n} (h : Steps x y n) (p : Move) : Steps x (y+shift m p) (n+1)

lemma Steps.trans {x y z : Point m} {a b : ℕ} (p : Steps x y a) (q : Steps y z b) :
    Steps x z (a+b) := by
  induction q with
  | stay => exact p
  | next _ g ih => exact ih.next g

lemma march (x : Point m) (p : Move) (n : ℕ) :
    Steps x (x+n • shift m p) n := by
  induction n with
  | zero => simpa using (Steps.stay (x:=x))
  | succ n ih => rw [succ_nsmul,← add_assoc]; exact ih.next p

lemma leg (x : Point m) (i : Axis) (z : ℤ) :
    Steps x (walk x i z) z.natAbs := by
  rw [walk]
  cases z with
  | ofNat n => simpa [shift,stepVec,YMCS.Torus.Prediction.d] using march x (i,false) n
  | negSucc n =>
    rw [show (Int.negSucc n).natAbs = n+1 from rfl,
      show Int.negSucc n = -(↑(n+1:ℕ):ℤ) by omega,neg_smul,natCast_zsmul,← smul_neg]
    exact march x (i,true) (n+1)

theorem shortest (x y : Point m) : Steps x y (Spatial.radius x y) := by
  have a : Steps x (first x y) (offset x y 0).natAbs := leg x 0 _
  have b : Steps (first x y) (second x y) (offset x y 1).natAbs := leg _ 1 _
  have c := (a.trans b).trans (leg (second x y) 2 (offset x y 2))
  rw [finish,← Spatial.split_radius] at c
  exact c

lemma Steps.dist {x y : Point m} {n : ℕ} (p : Steps x y n) : sep x y ≤ n := by
  induction p with
  | stay => simp [WilsonLoop.Marked.Ball.Slot.PairSum.gap]
  | @next y n h a ih =>
    rw [Nat.cast_succ]
    exact (Spatial.tri x y _).trans (add_le_add ih (shift_one y a))

variable {E : Type} [NormedAddCommGroup E]

theorem telescope (x y : Point m) (f : Point m → E) (B : ℝ)
    (h : ∀ z, sep x z ≤ sep x y → ∀ p, ‖f z - f (z + shift m p)‖ ≤ B) :
    ‖f x - f y‖ ≤ sep x y * B := by
  have b {z n} (p : Steps x z n) (g : (n:ℝ) ≤ sep x y) : ‖f x - f z‖ ≤ n * B := by
    induction p with
    | stay => simp
    | @next z n d a ih =>
      rw [Nat.cast_succ] at g ⊢
      have e : (n:ℝ) ≤ sep x y := by linarith
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f z) _).trans
        ((add_le_add (ih e) (h z (d.dist.trans e) a)).trans_eq (by ring))
  have c := b (shortest x y) (Spatial.radius_eq x y).le
  rwa [Spatial.radius_eq] at c

#print axioms shortest
#print axioms telescope

end YMCS.Torus.ParityClover.Grid.Cube
end
