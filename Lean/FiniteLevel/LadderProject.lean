import LadderRecut
/-!
# Bounding an individual odd weight by equal-volume recuts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Ladder
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Momentum Projection
variable {W : Shifts} {A : Sectors}

def Balance (F : Logs) (Q a y : ℕ) :=
  ∀ c d : ℕ, 0 < c → 0 < d → Even d → c*d = Q →
    primed F (a*c,d,y) ≤ 2 * primed F (1,a*Q,y)

def Narrow (F : Logs) (r x y : ℕ) :=
  primed F (1,x,y)^2 ≤ ((r:ℝ)+1/2)*primed F (2,x,y)

theorem project (S : System B l j) (h : Q = 2^n*2^n) (e : Even Q) (v : 0 < a)
    (z : 2 ≤ y) (k : Balance (B.logs l j) Q a y) (w : i ∈ S.modes (a*Q) y) :
    (2:ℝ)^n * B.scaledWeights l j (a*Q) y i ≤ 32 * primed (B.logs l j) (1,a*Q,y) := by
  have u : 0 < Q := by rw [h]; positivity
  have g : 0 < y := by omega
  obtain ⟨s,p,o,b⟩ := S.bin_odd e u v g w
  have q : Q*1 ∣ 2^(n+n) := by rw [mul_one,pow_add,h]
  have m : 0 ≤ primed (B.logs l j) (1,a*Q,y) := (exp_pos _).le
  have r : ∑ j ∈ range Q, bins S a Q y j ≤ 2*primed (B.logs l j) (1,a*Q,y) := by
    rw [S.bin_total e u v g]
    linarith
  have l := sector (f:=Momentum.canonical q) h p o r (by positivity) (by
    intro c M t d f j₁ _ eq
    obtain ⟨D,u₁⟩ := recut S q v z d f j₁ eq
    exact ⟨D,u₁.trans_le (k c _ d (by positivity) (j₁.mul_right _) eq)⟩)
  have a₁ := (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) Q)).trans l
  rw [h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at a₁
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  rw [h]
  linarith only [a₁]

#print axioms project
end YMCS.Marked.FiniteLevel.Ladder
