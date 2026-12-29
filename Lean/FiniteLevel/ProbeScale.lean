import BandTangent
/-!
# Polynomial budgets for crossing one spatial direction
The test at the origin has precision proportional to the inverse
square of m. At the nine enlarged points the loss is proportional to 1/m.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

variable {d n m : ℕ} {b : ℝ}

def allowance (m : ℕ) : ℝ := 1/(4096*(m:ℝ)^2)
def price (b : ℝ) (m : ℕ) : ℝ := 65536*b^4/m
def width (b : ℝ) (m : ℕ) : ℝ := 2*b^2/m

structure Scale (d : ℕ) (b : ℝ) (m : ℕ) : Prop where
  base : (d:ℝ)+1 ≤ b
  many : 64*b^2 ≤ m

lemma Scale.one (s : Scale d b m) : 1 ≤ b :=
  (le_add_of_nonneg_left (Nat.cast_nonneg d)).trans s.base

lemma Scale.large (s : Scale d b m) : 64 ≤ m := by
  have q : (64:ℝ) ≤ m := by linarith only [s.many,one_le_pow₀ s.one (n:=2)]
  exact_mod_cast q

lemma Scale.pos (s : Scale d b m) : 0 < m := (by decide : 0 < 64).trans_le s.large

lemma Scale.positive (s : Scale d b m) : 0 < allowance m := by
  have := s.pos
  unfold allowance
  positivity

lemma Scale.enough (s : Scale d b m) (v : n ≤ 12*m) :
    8*(n:ℝ)^2 * allowance m ≤ 1 := by
  have := s.pos
  have z : (n:ℝ) ≤ 12*m := by exact_mod_cast v
  unfold allowance
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg n) z 2,sq_nonneg (m:ℝ)]

lemma Scale.tight (s : Scale d b m) : 288*allowance m ≤ 1/m := by
  have q : (64:ℝ) ≤ m := by exact_mod_cast s.large
  have := s.pos
  unfold allowance
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg m),Nat.cast_nonneg (α:=ℝ) m]

lemma Scale.unit (s : Scale d b m) : 288*allowance m ≤ 1 := by
  have q : (64:ℝ) ≤ m := by exact_mod_cast s.large
  exact s.tight.trans (div_le_self (by norm_num) (by linarith only [q]))

lemma Scale.fits (s : Scale d b m) :
    3*allowance m ≤ width b m ∧ allowance m + b^2/m ≤ width b m ∧ width b m ≤ 1/16 := by
  have q : (0:ℝ) < m := Nat.cast_pos.mpr s.pos
  have z := s.tight.trans (div_le_div_of_nonneg_right (one_le_pow₀ s.one (n:=2)) q.le)
  unfold width
  rw [mul_div_assoc]
  exact ⟨by linarith only [z,s.positive],by linarith only [z,s.positive],
    by rw [← mul_div_assoc,div_le_iff₀ q]; linarith only [s.many]⟩

end SingleCut

#print axioms SingleCut.Scale.large
#print axioms SingleCut.Scale.positive
#print axioms SingleCut.Scale.enough
#print axioms SingleCut.Scale.tight
#print axioms SingleCut.Scale.fits

end FiveBox
end YMCS.Marked.FiniteLevel
