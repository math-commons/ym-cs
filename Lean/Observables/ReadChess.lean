import ReadFace

/-!
# The fully reflected product bounds every partial product with its own power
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

def Full (l : ℕ) (P : Plan m) (a b c : ℕ) (H : ℝ) :=
  ∀ᶠ w in BoxControl.fine, ‖observation l P a b c univ w‖ ≤ H^8

lemma Full.cycle (h : Full l P a b c H) : Full l (spin P) b c a H := by
  have z : univ.image Board.turn = univ :=
    image_univ_of_surjective (Finite.injective_iff_surjective.mp turn_inj)
  filter_upwards [h] with w u
  rw [← z,rotate_obs]
  exact u

lemma chess {f : Finset Vertex → ℂ} (p : f ∅ = 1)
    (y : ∀ j R, ‖f R‖^2 ≤ ‖f (copyFace j false R)‖ * ‖f (copyFace j true R)‖)
    (T : Finset Vertex) : ‖f T‖^8 ≤ ‖f univ‖^T.card := by
  let B := ‖f univ‖
  have z : 0 ≤ B := norm_nonneg _
  have g (J : Finset Axis) : ∀ T : Finset Vertex, (∀ j, j ∉ J → ClosedOn j T) →
      ‖f T‖^8 ≤ B^T.card := by
    induction J using Finset.induction_on with
    | empty =>
      intro R c
      rcases R.eq_empty_or_nonempty with rfl|t
      · simp [p]
      rw [closed_all t (fun j => c j (notMem_empty _)),card_univ,vertex_count]
    | @insert i J _ ih =>
      intro R c
      have bound (b : Bool) : ‖f (copyFace i b R)‖^8 ≤ B^(copyFace i b R).card := by
        apply ih
        intro j d
        by_cases v : j = i
        · subst j; exact closed_copy i b R
        exact keep_closed (c j (by simp [d,v])) i b
      apply le_of_sq_le_sq _ (pow_nonneg z _)
      rw [← pow_mul,Nat.mul_comm 8 2,pow_mul,sq (B^_),← pow_add,← copied_card i R,pow_add]
      have h := pow_le_pow_left₀ (sq_nonneg _) (y i R) 8
      rw [mul_pow] at h
      exact h.trans (mul_le_mul (bound false) (bound true) (by positivity) (pow_nonneg z _))
  exact g univ T (fun _ a => False.elim (a (mem_univ _)))

theorem Full.read (u : Full l P a b c H) (A : Room P a) (B : Room P b) (C : Room P c)
    (h : 0 ≤ H) (T : Finset Vertex) :
    ∀ᶠ w in BoxControl.fine, ‖observation l P a b c T w‖ ≤ H^T.card := by
  filter_upwards [u,eventually_all.mpr fun j => cuts j l A B C] with w v y
  have p : observation l P a b c ∅ w = 1 := by
    unfold observation avg pack
    simp [normalized (held w)]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 8 ≠ 0)).mp
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact (chess (f:=fun T => observation l P a b c T w) p y T).trans
    (pow_le_pow_left₀ (norm_nonneg _) v _)

#print axioms Full.cycle
#print axioms chess
#print axioms Full.read

end YMCS.Marked.InfiniteBox.FiniteRead
