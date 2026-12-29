import CornerParity
/-!
# Both orientations on the complete translated grid follow from three corner bounds
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}
lemma omitted (p : Exterior.mass (B.weights l j 1 x y) ≤ r + 1/2) (a : 0 < Q) (d : (128*(r+1))^2 ≤ Q) :
    B.tailAt l j r Q x y ≤ bound r 0 := by
  have g := B.unit l j one_pos x y
  have h : ∑' i, B.weights l j 1 x y (i+r) ≤ (r:ℝ)+1/2 := by
    have t := p
    rw [Exterior.mass,← g.sum.sum_add_tsum_nat_add r] at t
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun i _ => g.nn i)) t
  have z := submass ((summable_nat_add_iff r).mpr g.sum) (fun i => g.nn (i+r)) h
    (fun i => after_rank g p (Nat.le_add_left r i)) a d
  simpa only [Schedule.tailAt,B.weight_power,mul_one] using z

lemma odd_modes (p : Exterior.mass (B.weights l j 1 x y) ≤ r + 1/2)
    (h : ∀ i ∈ U x y, B.weights l j 1 x y i ≤ 1/4)
    (a : 0 < Q) (d : (128*(r+1))^2 ≤ Q) :
    B.oddAt l j U Q x y ≤ bound r 0 := by
  have g := B.unit l j one_pos x y
  have z := g.sum.indicator (U x y)
  have t := Set.indicator_nonneg (fun i (_ : i ∈ U x y) => g.nn i)
  have y₁ : ∑' i, (U x y).indicator (B.weights l j 1 x y) i ≤ (r:ℝ)+1/2 :=
    (z.tsum_le_tsum (fun i => Set.indicator_le_self' (fun k _ => g.nn k) i) g.sum).trans p
  have u : ∀ i, (U x y).indicator (B.weights l j 1 x y) i ≤ Ladder.loss r := by
    intro i
    rw [Set.indicator_apply]
    split
    · exact (h i (by assumption)).trans (loss_ge r)
    exact loss_nn r
  have l := submass z t y₁ u a d
  simpa only [Schedule.oddAt,Set.indicator_apply,ite_pow,zero_pow a.ne',B.weight_power,mul_one] using l


lemma Covered.control (k : Covered (B.logs l j) r L) (S : System B l j)
    (g : Size r Q) (p : 4*(r+1)^2 ≤ L) (v : 0 < a) (x₁ : Within L (a*Q))
    (y₁ : Within L y) (z : 2 ≤ y) :
    max (B.tailAt l j r Q (a*Q) y) (B.oddAt l j S.modes Q (a*Q) y) ≤ bound r 0 := by
  have m := k.mass p x₁ y₁
  exact max_le (omitted m g.pos g.large)
    (odd_modes m (fun _ w => k.odd S g p v x₁ y₁ z w) g.pos g.large)

theorem Three.start (k : Three (B.logs l j) L (r+1/4)) (g : Size r Q)
    (u : widthAt r * Q ≤ L) (o : 0 < r) (S : System B l j) :
    OnGrid r (B.rate l j r S.modes) Q (bound r 0) := by
  have v := k.covered o
  have p : 4*(r+1)^2 ≤ L := by
    have a := u.trans' (Nat.le_mul_of_pos_left _ (show 0 < widthAt r by unfold widthAt; omega))
    refine le_trans ?_ (g.large.trans a)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have w {i : ℕ} (e : 1 ≤ i) (b : i ≤ widthAt r) : Within L (i*Q) :=
    ⟨Nat.mul_pos e g.pos,(Nat.mul_le_mul_right _ b).trans u⟩
  intro a b i j₁ h d
  exact max_le (v.control S g p i (w i j₁) (w h d) (g.two.trans (Nat.le_mul_of_pos_left _ h)))
    (v.control S g p h (w h d) (w i j₁) (g.two.trans (Nat.le_mul_of_pos_left _ i)))

#print axioms omitted
#print axioms odd_modes
#print axioms Covered.control
#print axioms Three.start
end YMCS.Marked.FiniteLevel.Corner
