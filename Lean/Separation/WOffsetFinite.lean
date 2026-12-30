import WOffsetTime
import WOffsetStrip
/-! Sharp spatial estimate with independent averaging and reflection lengths. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

variable {R u d : ℤ} {c θ : ℝ} {P : StripFrame}

lemma smear_length (t : TimeRoom N R u) (p : 0 < c)
    (price : c * (N 2).val ≤ (R:ℝ)) (l : 1 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ 2*(m-1) ≤ (N 2).val ∧ ((N 2).val:ℝ) ≤ m * (n / c) ∧
      ∀ i j : Fin m, (n:ℤ)*|(i.val:ℤ)-j.val| ≤ R := by
  let m := R.toNat / n + 1
  have v : n * (m-1) ≤ R.toNat := Nat.mul_div_le _ _
  have w : R.toNat < m*n := (Nat.div_lt_iff_lt_mul l).mp (Nat.lt_succ_self _)
  have w' : (R:ℝ) < (m:ℝ)*n := by exact_mod_cast (show R < (m:ℤ)*n by omega)
  have s : m-1 ≤ R.toNat := (Nat.le_mul_of_pos_left _ l).trans v
  obtain ⟨z,r,e,y,_⟩ := t
  have e' : (N 2).val = r+1+r+1 := e
  refine ⟨m,Nat.succ_pos _,by omega,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ p,mul_comm]
    exact price.trans w'.le
  intro i j
  have x : |(i.val:ℤ)-j.val| ≤ ((m-1:ℕ):ℤ) := by rw [abs_le];omega
  refine (mul_le_mul_of_nonneg_left x (by positivity : (0:ℤ) ≤ n)).trans ?_
  rw [← Nat.cast_mul]
  omega

theorem square_witness (A : Priced N β k a θ) (B : Priced N β k b θ) (lt : θ < 1)
    (t : TimeRoom N R u) (gap : StripFrame.Room P N a b R d)
    (p : 0 < c) (price : c * (N 2).val ≤ (R:ℝ)) (l : 1 ≤ n)
    (v : Plane.Base N) (h : ℤ) {ε : ℝ} (e : 2*modulus θ c / n ≤ ε) :
    Witness R h ε (charge θ (n/c)) (StripFrame.read β k a b (P.offset v (d+h)) u)
      (StripFrame.read β k a b (P.offset v d) u) := by
  obtain ⟨m,s,r,y,g⟩ := smear_length t p price l
  apply StripFrame.witness A B lt gap v u h s r y
  intro w i j
  rw [add_sub_assoc]
  exact (time_motion A B t p price w l (g i j)).trans e

theorem space_motion (A : Priced N β k a θ) (B : Priced N β k b θ) (lt : θ < 1)
    (t : TimeRoom N R u) (gap : StripFrame.Room P N a b R d)
    (p : 0 < c) (price : c * (N 2).val ≤ (R:ℝ))
    (v : Plane.Base N) {h : ℤ} (l : 1 ≤ n) {L : ℕ} (z : 1 ≤ L) (step : (L:ℤ) * |h| ≤ R) :
    ‖StripFrame.read β k a b (P.offset v (d+h)) u -
      StripFrame.read β k a b (P.offset v d) u‖ ≤
      4*modulus θ c / n + 2*charge θ (n/c) / L := by
  refine ((square_witness A B lt t gap p price l v h le_rfl).estimate z step).trans_eq ?_
  ring

#print axioms square_witness
#print axioms space_motion

end YMCS.Torus.WilsonLoop.Time.Separation
