import DiskSample
/-!
# A finite schedule of times and Taylor tolerances
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

def priceAt (K : ℕ) (B : ℝ) (i : ℕ) := (16*K:ℝ)^(K-i)*B
def startAt (K : ℕ) (s : ℝ) (i : ℕ) := s+i/(4*K)

lemma price_step (o : i < K) (B : ℝ) :
    priceAt K B i = (16*K:ℝ)*priceAt K B (i+1) := by
  unfold priceAt
  rw [show K-i = K-(i+1)+1 by omega,pow_succ]
  ring

lemma price_floor (k : 0 < K) (v : 0 ≤ B) (i : ℕ) : B ≤ priceAt K B i := by
  have e : (1:ℝ) ≤ K := by exact_mod_cast k
  exact le_mul_of_one_le_left v (one_le_pow₀ (by linarith))

lemma price_falls (k : 0 < K) (v : 0 ≤ B) (o : i < K) :
    exp (-priceAt K B i) ≤ exp (-priceAt K B (i+1)) := by
  rw [exp_le_exp,neg_le_neg_iff,price_step o]
  have e : (1:ℝ) ≤ K := by exact_mod_cast k
  exact le_mul_of_one_le_left (v.trans (price_floor k v _)) (by linarith)

lemma start_upper (iK : i ≤ K) (k : 0 < K) (u : s ≤ 3/4) :
    startAt K s i ≤ 1 := by
  have h : (i:ℝ)/(4*K) ≤ 1/4 := by
    have g : (i:ℝ) ≤ K := by exact_mod_cast iK
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 4*K)]
    linarith
  exact (add_le_add u h).trans (by norm_num)

lemma start_lower (u : 1/2 ≤ s) (i K : ℕ) : 1/2 ≤ startAt K s i :=
  u.trans (le_add_of_nonneg_right (by positivity))

lemma start_step (u : 1/2 ≤ s) (o : i < K) (v : startAt K s (i+1) ≤ t)
    (w : t ≤ 1) :
    startAt K s i ≤ t ∧ 1/(4*K) ≤ t/startAt K s i - 1 ∧ t/startAt K s i ≤ 2 := by
  have k : 0 < K := by omega
  have a : startAt K s i + 1/(4*K) ≤ t := by
    simpa only [startAt,Nat.cast_add,Nat.cast_one,add_div,add_assoc] using v
  have d := start_lower u i K
  have b : 0 < startAt K s i := by linarith
  have e : 0 ≤ 1/(4*(K:ℝ)) := by positivity
  refine ⟨by linarith,?_,(div_le_iff₀ b).mpr (by linarith)⟩
  rw [le_sub_iff_add_le,le_div_iff₀ b,add_mul,one_mul]
  linarith only [a,mul_le_of_le_one_right e (show startAt K s i ≤ 1 by linarith)]

#print axioms price_step
#print axioms price_floor
#print axioms price_falls
#print axioms start_upper
#print axioms start_lower
#print axioms start_step

end YMCS.Marked.FiniteLevel.ThinDisk
