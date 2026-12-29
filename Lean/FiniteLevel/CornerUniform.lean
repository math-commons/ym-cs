import CornerPeak
/-!
# A common upper bound relative to the leading weight on every equal-volume recut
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

def Covered (F : Logs) (r L : ℕ) :=
  ∀ t x y, Within L t → Within L x → Within L y →
    value F L (t,x,y) ≤ (r:ℝ)+1/4

lemma Three.covered (h : Three (B.logs l j) L (r+1/4)) (p : 0 < r) :
    Covered (B.logs l j) r L :=
  fun _ _ _ => h.upper (by linarith only [show (1:ℝ) ≤ r by exact_mod_cast p])

lemma equal_vol (F : Logs) (L t x y a b : ℕ) (e : t*x = a) (z : y = b) :
    value F L (t,x,y) = change F L a b * primed F (t,x,y) := by
  rw [reprime,change,change,← exp_nat_mul,← e,← z,Nat.cast_mul]
  ring_nf

lemma Covered.relative (h : Covered (B.logs l j) r L) (p : 4*(r+1)^2 ≤ L)
    (i : Within L x) (k : Within L y) (u : Within L a) (v : Within L b)
    (e : a*b = x) :
    primed (B.logs l j) (a,b,y) ≤ (r+1/2)*B.peak l j 1 x y := by
  have z := i.1.trans_le i.2
  have g := convert (line B l j L x y) (lower B l j ⟨z,le_rfl⟩ i k) p
    (h 1 x y ⟨one_pos,z⟩ i k)
  have t := (h _ _ _ u v k).trans g
  rw [equal_vol _ _ _ _ _ _ _ e rfl,weights] at t
  have m : 0 < change (B.logs l j) L x y := exp_pos _
  rw [Schedule.peak,pow_one]
  apply le_of_mul_le_mul_left _ m
  exact t.trans_eq (by ring)

lemma Covered.mass (h : Covered (B.logs l j) r L) (p : 4*(r+1)^2 ≤ L)
    (i : Within L x) (k : Within L y) :
    Exterior.mass (B.weights l j 1 x y) ≤ r + 1/2 := by
  have g := h.relative p i k ⟨one_pos,i.1.trans_le i.2⟩ i (Nat.one_mul x)
  rw [Ladder.at_one,mul_comm ((r:ℝ)+1/2)] at g
  exact le_of_mul_le_mul_left g (B.peak_pos ..)

#print axioms Three.covered
#print axioms equal_vol
#print axioms Covered.relative
#print axioms Covered.mass
end YMCS.Marked.FiniteLevel.Corner
