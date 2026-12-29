import BandTwoPhysical

/-!
# The chessboard comparison for an entire marked word
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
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

lemma rp_square (e : Cut N r) (g : ∀ j, margin r 2 (x j)) (f : Front T)
    (w : Mesh 1) (l : ℕ) (p : Fin m → Label) :
    normRP (beta 1 w.a) l (pack w l p x T) ^ 2 ≤ ‖avg w l p x (Board.join T T)‖ := by
  rw [(early_pack e g f w l p).square (held w) l,← pair_norm _ _ _ _ f f]
  exact Complex.re_le_norm _

lemma cs (e : Cut N r) (g : ∀ j, margin r 2 (x j)) (f : Front T) (i : Front R)
    (w : Mesh 1) (l : ℕ) (p : Fin m → Label) :
    ‖avg w l p x (Board.join T R)‖^2 ≤
      ‖avg w l p x (Board.join T T)‖ * ‖avg w l p x (Board.join R R)‖ := by
  rw [← pair_norm _ _ _ _ f i]
  have a := rp_schwarz (held w) l (early_pack e g f w l p) (early_pack e g i w l p)
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul (rp_square e g f w l p) (rp_square e g i w l p)
    (sq_nonneg _) (norm_nonneg _)

def Cuts (j : Axis) : Prop :=
  ∀ {m : ℕ} {P : Plan m} {a b c : ℕ} (l : ℕ), Room P a → Room P b → Room P c →
    ∀ᶠ w in BoxControl.fine, ∀ T, ‖observation l P a b c T w‖^2 ≤
      ‖observation l P a b c (copyFace j false T) w‖ *
      ‖observation l P a b c (copyFace j true T) w‖

lemma cut_time : Cuts 2 := by
  intro m P a b c l _ _ C
  filter_upwards [C.safe] with w g
  intro T
  have z := cs (LengthChange.count (full w a) (full w b) (cut w c) (cut w c))
    (g.margin a b) (part_front false T) (part_front true T) w l P.labels
  have same (a : Bool) : Board.join (frontPart a T) (frontPart a T) = copyFace 2 a T := by
    ext v; rw [join_parts,ite_self]
  have all : Board.join (frontPart false T) (frontPart true T) = T := by
    ext v; rw [join_parts,copy_mem]; cases v 2 <;> simp
  rw [all,same,same] at z
  exact z

lemma Cuts.cycle {j : Axis} (h : Cuts j) : Cuts (cyc j) := by
  intro m P a b c l A B C
  filter_upwards [h l B.spin_room C.spin_room A.spin_room] with w k
  intro T
  have g := k (T.image Board.turn)
  rwa [← turn_copy,← turn_copy,rotate_obs,rotate_obs,rotate_obs] at g

theorem cuts (j : Axis) : Cuts j := by
  fin_cases j
  · exact cut_time.cycle
  · exact Cuts.cycle (Cuts.cycle cut_time)
  exact cut_time

#print axioms rp_square
#print axioms cs
#print axioms cut_time
#print axioms Cuts.cycle
#print axioms cuts

end YMCS.Marked.InfiniteBox.FiniteRead
