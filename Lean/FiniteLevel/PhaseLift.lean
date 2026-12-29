import OddRows
/-!
# Odd inverse rows in a primitive additive character
Only divisibility by the period and the additive law are needed.
The same character and inverse convention must be used in each projection.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Projection
variable {s j u z M W k : ℕ}

structure Phase (M W : ℕ) where
  χ : ℤ → ℂ
  add : ∀ x y, χ (x+y) = χ x * χ y
  norm : ∀ x, ‖χ x‖ = 1
  trivial : ∀ x, χ x = 1 ↔ (M:ℤ)*W ∣ x
  inv : ℕ → ℤ
  correct : ∀ u : ℕ, Odd u → Int.ModEq ((M:ℤ)*W) ((u:ℤ)*inv u) 1

lemma inverse_linear {m w a b r h : ℤ}
    (d : w ∣ m) (p : Int.ModEq (m*w) (a*r) 1)
    (q : Int.ModEq (m*w) ((a+m*b)*h) 1) :
    Int.ModEq (m*w) h (r-m*b*r^2) := by
  have t : Int.ModEq (m*w) (m^2*b^2*r^2) 0 := by
    obtain ⟨i,g⟩ := d
    rw [Int.modEq_zero_iff_dvd]
    exact ⟨i*b^2*r^2,by rw [g]; ring⟩
  have x : Int.ModEq (m*w) ((a+m*b)*(r-m*b*r^2)) 1 := by
    have e := (p.add ((Int.ModEq.refl (n:=m*w) (m*b*r)).sub (p.mul_left (m*b*r)))).sub t
    convert e using 1 <;> ring
  have y := (x.mul_left h).symm.trans (by
    convert q.mul_left (r-m*b*r^2) using 1
    ring)
  simpa using y

namespace Phase
variable (f : Phase M W)

lemma periodic {x y : ℤ} (p : Int.ModEq ((M:ℤ)*W) x y) : f.χ x = f.χ y := by
  have h := (f.trivial _).mpr (Int.modEq_iff_dvd.mp p)
  conv_rhs => rw [show y = x+(y-x) by ring, f.add,h,mul_one]

lemma multiple (a : ℤ) (n : ℕ) : f.χ (n*a) = f.χ a ^ n := by
  induction n with
  | zero => simpa using (f.trivial 0).mpr (dvd_zero _)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,f.add,ih,pow_succ]

def ratio (s j u : ℕ) : ℂ :=
  f.χ (-(M:ℤ) * ((s:ℤ)+j*f.inv u^2))

lemma closes (s j u : ℕ) : f.ratio s j u ^ W = 1 := by
  rw [ratio,← f.multiple,f.trivial]
  exact ⟨-((s:ℤ)+j*f.inv u^2),by ring⟩

lemma survives (m : 0 < M) (p : Odd u) (a : f.ratio s j u = 1) :
    (j+s*u^2) % W = 0 := by
  rw [ratio,f.trivial,neg_mul,dvd_neg] at a
  have d := (mul_dvd_mul_iff_left (by exact_mod_cast m.ne' : (M:ℤ) ≠ 0)).mp a
  have h := (f.correct u p).of_dvd (dvd_mul_left (W:ℤ) M)
  have t : Int.ModEq (W:ℤ) (((s:ℤ)+j*f.inv u^2)*u^2) ((j:ℤ)+s*u^2) := by
    convert ((h.pow 2).mul_left (j:ℤ)).add (Int.ModEq.refl ((s:ℤ)*u^2)) using 1 <;> ring
  have v := t.dvd_iff.mp (dvd_mul_of_dvd_left d _)
  rw [← Nat.dvd_iff_mod_eq_zero,← Int.natCast_dvd_natCast]
  push_cast
  exact v

def value (s j u : ℕ) : ℂ := f.χ ((j:ℤ)*f.inv u - s*(u:ℤ))

lemma row_phase (d : W ∣ M) (e : Even M) (p : Odd u) (s j z : ℕ) :
    f.value s j (u+M*z) = f.value s j u * f.ratio s j u ^ z := by
  have t := f.correct (u+M*z) (p.add_even (e.mul_right _))
  push_cast at t
  have x := inverse_linear (Int.natCast_dvd_natCast.mpr d) (f.correct u p) t
  unfold value ratio
  rw [← f.multiple,← f.add]
  apply f.periodic
  push_cast
  convert (x.mul_left (j:ℤ)).sub (Int.ModEq.refl ((s:ℤ)*(u+M*(z:ℤ)))) using 1
  ring

end Phase
end Projection

#print axioms Projection.inverse_linear
#print axioms Projection.Phase.periodic
#print axioms Projection.Phase.multiple
#print axioms Projection.Phase.closes
#print axioms Projection.Phase.survives
#print axioms Projection.Phase.row_phase

end FiveBox
end YMCS.Marked.FiniteLevel
