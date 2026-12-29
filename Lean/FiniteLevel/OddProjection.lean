import DyadicSplit
/-!
# The ordinary discrete Fourier projection and its input from tilted cuts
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

variable {Q c : ℕ}

def trace (f : Phase M W) (A : ℕ → ℝ) (m : ℤ) :=
  ∑ j ∈ range (M*W), (A j:ℂ) * f.χ (j*m)

def flow (f : Phase Q 1) (A : ℕ → ℝ) (s m : ℕ) :=
  (f.χ (-(s:ℤ)*m) * trace f A m).re

lemma phase_sum (f : Phase Q 1) (p : j < Q) (q : s < Q) :
    ∑ m ∈ range Q, f.χ (((j:ℤ)-s)*m) = if j = s then (Q:ℂ) else 0 := by
  have z := (f.trivial 0).mpr (dvd_zero _)
  split
  · next e => simp [e,z]
  next e =>
    have h : f.χ ((j:ℤ)-s) ≠ 1 := by
      intro v
      rw [f.trivial,Nat.cast_one,mul_one,← Int.modEq_iff_dvd,Int.natCast_modEq_iff] at v
      exact e (v.eq_of_lt_of_lt q p).symm
    have k : f.χ ((j:ℤ)-s)^Q = 1 := by
      rw [← f.multiple,f.trivial,Nat.cast_one,mul_one]
      exact dvd_mul_right _ _
    have a := geom_sum_mul (f.χ ((j:ℤ)-s)) Q
    rw [k,sub_self] at a
    simp_rw [mul_comm ((j:ℤ)-s), f.multiple]
    exact (mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr h)

theorem isolate (f : Phase Q 1) (A : ℕ → ℝ) (q : s < Q) :
    ∑ m ∈ range Q, flow f A s m = Q * A s := by
  unfold flow
  rw [← Complex.re_sum]
  have e (m : ℕ) : f.χ (-(s:ℤ)*m) * trace f A m =
      ∑ j ∈ range Q, (A j:ℂ) * f.χ (((j:ℤ)-s)*m) := by
    rw [trace,Nat.mul_one,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm,← f.add,show -(s:ℤ)*m+j*m = ((j:ℤ)-s)*m by ring]
  simp_rw [e]
  rw [sum_comm]
  have h (j : ℕ) (p : j ∈ range Q) :
      ∑ m ∈ range Q, (A j:ℂ) * f.χ (((j:ℤ)-s)*m) =
      if j = s then (A s:ℂ)*Q else 0 := by
    rw [← mul_sum,phase_sum f (mem_range.mp p) q]
    split <;> simp_all
  rw [sum_congr rfl h]
  simp [q,Complex.mul_re,mul_comm]

lemma zero_flow (f : Phase Q 1) (A : ℕ → ℝ) (s : ℕ) :
    flow f A s 0 = ∑ j ∈ range Q, A j := by
  have z := (f.trivial 0).mpr (dvd_zero _)
  simp [flow,trace,z,Complex.re_sum]

/-- A single family of new spectral weights for the whole set of odd shifts. -/
structure Recut (f : Phase Q 1) (A : ℕ → ℝ) (c M W : ℕ) where
  g : Phase M W
  weights : ℕ → ℝ
  nn : ∀ j, 0 ≤ weights j
  compatible : ∀ a : ℤ, f.χ (c*a) = g.χ a
  read : ∀ u, Odd u → u < M*W → trace f A ((c:ℤ)*u) = trace g weights (g.inv u)

namespace Recut
variable {f : Phase Q 1} {A : ℕ → ℝ} (D : Recut f A c M W)

lemma change (p : Odd u) (q : u < M*W) (s : ℕ) :
    flow f A s (c*u) = ∑ j ∈ range (M*W), D.weights j * (D.g.value s j u).re := by
  unfold flow
  rw [Nat.cast_mul,D.read _ p q,show -(s:ℤ)*(c*u) = (c:ℤ)*(-s*u) by ring,
    D.compatible,trace,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,← D.g.add,show -(s:ℤ)*u+j*D.g.inv u =
    (j:ℤ)*D.g.inv u - s*u by ring]
  simp [Phase.value,Complex.mul_re]

end Recut
end Projection

#print axioms Projection.phase_sum
#print axioms Projection.isolate
#print axioms Projection.zero_flow
#print axioms Projection.Recut.change

end FiveBox
end YMCS.Marked.FiniteLevel
