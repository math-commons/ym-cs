import WilsonCuts
/-!
# Strip data on the actual Wilson mesh
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Schedule
variable {B : Schedule} {l j r t m x y : ℕ} {U : Modes}

def boxZ (B : Schedule) (l j t y m x : ℕ) :=
  primed (B.logs l j) (m*t,x*t,y) / B.peak l j t t y ^ (x*m)

def relativePeak (B : Schedule) (l j t y : ℕ) (u : Bool) (x : ℕ) :=
  (if u then B.peak l j t (x*t) y else B.peak l j t y (x*t)) / B.peak l j t t y ^ x

def directionW (B : Schedule) (l j t y : ℕ) (u : Bool) (x : ℕ) :=
  if u then B.weights l j t (x*t) y else B.weights l j t y (x*t)

def directionD (B : Schedule) (l j : ℕ) (U : Modes) (t y : ℕ) (u : Bool) (m x : ℕ) :=
  if u then B.oddAt l j U (m*t) (x*t) y else B.oddAt l j U (m*t) y (x*t)

lemma box_cut (v : B.Cuts l j U) (a : 0 < t) (b : 0 < y)
    (u : Bool) (p : 0 < m) (q : 0 < x) :
    B.boxZ l j t y m x = B.relativePeak l j t y u x ^ m *
      moments (B.directionW l j t y u x) m := by
  unfold boxZ relativePeak directionW
  cases u
  · rw [v.swap _ _ _ (Nat.mul_pos p a) (Nat.mul_pos q a) b]
    simp only [Bool.false_eq_true,if_false,trace_scaled a p,div_pow,← pow_mul]
    ring
  simp only [if_true,trace_scaled a p,div_pow,← pow_mul]
  ring

lemma box_half (B : Schedule) (l j : ℕ) (U : Modes) (t y m x : ℕ) :
    B.boxZ l j t y m x - 2 * B.relativePeak l j t y true x ^ m *
      B.directionD l j U t y true m x =
    B.shift l j U (m*t) (x*t) y / B.peak l j t t y ^ (x*m) := by
  simp only [boxZ,relativePeak,directionD,if_true,div_pow,← pow_mul,shift,odd_scaled]
  have h : B.peak l j (m*t) (x*t) y = (B.peak l j t (x*t) y)^m := by
    unfold peak
    rw [Nat.mul_comm m t,pow_mul]
  rw [h]
  ring

lemma box_third (v : B.Cuts l j U) (a : 0 < t) (b : 0 < y) (e : Even y)
    {k : ℕ} (p : 0 < k) :
    Spectator (fun n => B.boxZ l j t y 1 (k+n) - 2 * B.relativePeak l j t y false (k+n) *
      B.directionD l j U t y false 1 (k+n)) := by
  have w := sampled_spectator (v.spectator t y a b e) p a (B.peak_pos l j t t y)
  convert w using 1
  funext n
  simp only [boxZ,relativePeak,directionD,Bool.false_eq_true,if_false,one_mul,mul_one,shift,odd_scaled]
  rw [v.swap _ _ _ a (Nat.mul_pos (by omega) a) b]
  ring

def Cuts.strip (v : B.Cuts l j U) (a : 0 < t) (b : 0 < y) (e : Even y) : Strip where
  z := B.boxZ l j t y
  g := B.relativePeak l j t y
  w := B.directionW l j t y
  d := B.directionD l j U t y
  unit := by
    intro u x _
    cases u <;> exact B.unit l j a _ _
  pos := by
    intro u x _
    cases u <;> exact div_pos (B.peak_pos ..) (pow_pos (B.peak_pos ..) _)
  base := by simp [relativePeak,(B.peak_pos l j t t y).ne']
  cut := fun u _ _ p q => box_cut v a b u p q
  flip := by
    intro m x p q
    unfold boxZ
    rw [v.transpose (Nat.mul_pos p a) (Nat.mul_pos q a) b,Nat.mul_comm x m]
  nn := by
    intro u m x
    cases u <;> exact B.odd_nn l j U _ _ _
  cool := by
    intro u m x p q
    cases u <;> simp only [directionD,Bool.false_eq_true,if_false,if_true,one_mul]
    · exact B.odd_cools l j U _ _ _ _ a b (Nat.mul_pos q a) p
    exact B.odd_cools l j U _ _ _ _ a (Nat.mul_pos q a) b p
  seam := by
    intro m x p q
    rw [box_half,box_half,mul_assoc 2 x t,mul_assoc 2 m t,
      v.half _ _ _ (Nat.mul_pos p a) (Nat.mul_pos q a) b,show 2*x*m = 2*m*x by ring]
  third := fun _ p => box_third v a b e p

end Schedule

#print axioms Schedule.box_cut
#print axioms Schedule.box_half
#print axioms Schedule.box_third
#print axioms Schedule.Cuts.strip

end FiveBox
end YMCS.Marked.FiniteLevel
