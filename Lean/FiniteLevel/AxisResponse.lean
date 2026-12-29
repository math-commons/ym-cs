import AxisGreen
/-!
# Uniqueness of the periodic response and the off-contact clover filter
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial

variable {x y p q s t r d z : ℝ} {N n i j m : ℕ}


variable {f : ℕ → ℝ}
structure Response (s : ℝ) (N : ℕ) (f : ℕ → ℝ) : Prop where
  ends : f N = f 0
  jump : (2+s)*f 0 - f 1 - f (N-1) = 1
  away : ∀ j, j+2 ≤ N → (2+s)*f (j+1) = f j + f (j+2)

lemma solves (a : 0 < s) (u : 0 < N) : Response s N (green s N) :=
  ⟨endpoint s N,source a u,fun _ => interior a.le⟩

lemma maximum (a : 0 < s) {x y z : ℝ}
    (h : (2+s)*x = y+z) (v : |y| ≤ |x|) (w : |z| ≤ |x|) : |x| = 0 := by
  have b := (abs_add_le y z).trans (add_le_add v w)
  rw [← h,abs_mul,abs_of_pos (by linarith : 0 < 2+s)] at b
  by_contra c
  linarith only [b,mul_pos a (lt_of_le_of_ne (abs_nonneg x) (Ne.symm c))]

lemma Response.unique (a : 0 < s) (u : 0 < N) (v : Response s N f) (j : ℕ) (q : j ≤ N) :
    f j = green s N j := by
  let g := fun i => f i - green s N i
  obtain ⟨m,hm,max⟩ := exists_max_image (range (N+1)) (fun i => |g i|) ⟨0,by simp⟩
  have le : m ≤ N := Nat.le_of_lt_succ (mem_range.mp hm)
  have h (i : ℕ) (p : i ≤ N) : |g i| ≤ |g m| := max i (mem_range.mpr (Nat.lt_succ_of_le p))
  have z : |g m| = 0 := by
    by_cases b : m = 0 ∨ m = N
    · have e : g m = g 0 := by
        rcases b with rfl | rfl
        · rfl
        simp only [g,v.ends,endpoint]
      apply maximum a (y:=g 1) (z:=g (N-1)) _ (h 1 u) (h _ (by omega))
      rw [e]
      unfold g
      linarith only [v.jump,source a u]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have k : i+2 ≤ N := by omega
    apply maximum a (y:=g i) (z:=g (i+2)) _ (h i (by omega)) (h _ k)
    unfold g
    linarith only [v.away i k,interior a.le k]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((h j q).trans_eq z) (abs_nonneg _)))

def smooth (f : ℕ → ℝ) (n : ℕ) := (f (n-1) + 2*f n + f (n+1))/4

lemma Response.smoothed (v : Response s N f) (p : 1 ≤ n) (q : n < N) :
    smooth f n = (1+s/4)*f n := by
  have h := v.away (n-1) (by omega)
  rw [show n-1+1 = n by omega, show n-1+2 = n+1 by omega] at h
  unfold smooth
  linarith only [h]

#print axioms solves
#print axioms maximum
#print axioms Response.unique
#print axioms Response.smoothed

end YMCS.Marked.FiniteLevel.MixedUV.Axial
