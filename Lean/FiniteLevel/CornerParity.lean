import CornerUniform
/-!
# The normalized corner bounds control all odd sectors on the grid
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

open Momentum Projection

lemma split (e : a*b = x) (w : Within L x) : Within L a ∧ Within L b := by
  have p : 0 < a*b := e.symm ▸ w.1
  have k := Nat.pos_of_mul_pos_right p
  have h := Nat.pos_of_mul_pos_left p
  exact ⟨⟨k,(Nat.le_mul_of_pos_right _ h).trans (e.trans_le w.2)⟩,
    ⟨h,(Nat.le_mul_of_pos_left _ k).trans (e.trans_le w.2)⟩⟩

theorem Covered.odd (k : Covered (B.logs l j) r L) (S : System B l j)
    (g : Size r Q) (p : 4*(r+1)^2 ≤ L) (v : 0 < a) (x₁ : Within L (a*Q))
    (y₁ : Within L y) (z : 2 ≤ y) (w : i ∈ S.modes (a*Q) y) :
    B.weights l j 1 (a*Q) y i ≤ 1/4 := by
  obtain ⟨n,h,o⟩ := g.scale
  obtain ⟨s,j₁,t,b₁⟩ := S.bin_odd g.even g.pos v y₁.1 w
  let P := B.peak l j 1 (a*Q) y
  have M : 0 < P := B.peak_pos ..
  have q : Q*1 ∣ 2^(n+n) := by rw [mul_one,pow_add,h]
  have u : ∑ j ∈ range Q, bins S a Q y j ≤ (r+1/2)*P := by
    rw [S.bin_total g.even g.pos v y₁.1]
    exact k.relative p x₁ y₁ ⟨one_pos,x₁.1.trans_le x₁.2⟩ x₁ (Nat.one_mul _)
  have m := sector (f:=Momentum.canonical q) h j₁ t u (by positivity) (by
    intro c D t₁ u₁ v₁ e _ eq
    obtain ⟨V,H⟩ := recut S q v z u₁ v₁ e eq
    have f : a*c*(D*2^t₁) = a*Q := by rw [Nat.mul_assoc,eq]
    exact ⟨V,H.trans_le (k.relative p x₁ y₁ (split f x₁).1 (split f x₁).2 f)⟩)
  have r₁ := (mul_le_mul_of_nonneg_left b₁ (Nat.cast_nonneg (α:=ℝ) Q)).trans m
  have d : (Q:ℝ) = 2^n*2^n := by exact_mod_cast h
  have e := B.scale_eq l j 1 (a*Q) y i
  rw [pow_one] at e
  rw [d,e] at r₁
  have n₁ : 128*((r:ℝ)+1) ≤ 2^n := by exact_mod_cast o
  have a₁ : (2:ℝ)^n * B.weights l j 1 (a*Q) y i ≤ 16*(r+1/2) := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n * P by positivity)
    unfold P at *
    linarith only [r₁]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  linarith only [n₁,a₁,Nat.cast_nonneg (α:=ℝ) r]

#print axioms split
#print axioms Covered.odd
end YMCS.Marked.FiniteLevel.Corner
