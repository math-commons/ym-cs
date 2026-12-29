import FiveBounds

/-! The trace supplies an integer without counting a noncompact spectrum.
A threshold at one third gives a factor four rounding estimate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ObservationGrid Torus.ShortTrace

def purityInv (F : Box) (x y : ℝ) := exp (2*F 1 x y - F 2 x y)

structure Moments (z : ℕ → ℝ) (N V : ℝ) : Prop where
  positive : 0 < N
  nn : ∀ i, 0 ≤ z i
  order : Antitone z
  one : HasSum z N
  two : HasSum (fun i => (z i)^2) N
  three : HasSum (fun i => (z i)^3) (N * exp V)

variable {z : ℕ → ℝ} {N V x y : ℝ} {F : Box}

theorem Trace.moments (w : Trace F) (a : 0 < x) (b : 0 < y) :
    ∃ z, Moments z (purityInv F x y) (bend F x y) := by
  obtain ⟨X,r⟩ := w.lists a b
  let D := exp (F 1 x y - F 2 x y)
  have d : 0 < D := exp_pos _
  have m (j : ℕ) (h : 0 < j) :
      HasSum (fun i => (X i*D)^j) (exp (F j x y + j*(F 1 x y-F 2 x y))) := by
    have t := (r.2.2 j (by exact_mod_cast h)).mul_right (D^j)
    simp only [Real.rpow_natCast] at t
    simp only [mul_pow,exp_add,Real.exp_nat_mul]
    exact t
  refine ⟨fun i => X i*D,exp_pos _,fun i => mul_nonneg (r.1 i) d.le,
    fun _ _ e => mul_le_mul_of_nonneg_right (r.2.1 e) d.le,?_,?_,?_⟩
  · have h := m 1 (by decide)
    norm_num only [pow_one,Nat.cast_one,one_mul] at h
    rwa [show F 1 x y + (F 1 x y - F 2 x y) = 2*F 1 x y-F 2 x y by ring] at h
  · have h := m 2 (by decide)
    norm_num only [Nat.cast_ofNat] at h
    rwa [show F 2 x y + 2*(F 1 x y - F 2 x y) = 2*F 1 x y-F 2 x y by ring] at h
  have h := m 3 (by decide)
  norm_num only [Nat.cast_ofNat] at h
  unfold purityInv bend
  rw [← exp_add,show 2*F 1 x y-F 2 x y+(F 1 x y+F 3 x y-2*F 2 x y) =
    F 3 x y+3*(F 1 x y-F 2 x y) by ring]
  exact h

theorem Moments.one_le (m : Moments z N V) : 1 ≤ N := by
  have q : ∀ i, (z i)^2 ≤ z i*N := fun i => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_hasSum m.one i fun j _ => m.nn j) (m.nn i)
  have e := hasSum_le q m.two (m.one.mul_right N)
  exact (mul_le_mul_iff_right₀ m.positive).mp (by simpa using e)

theorem Moments.defect (m : Moments z N V) :
    HasSum (fun i => z i*(z i-1)^2) (N*(exp V - 1)) := by
  have q := (m.three.sub (m.two.mul_left 2)).add m.one
  rw [show (fun i => z i*(z i-1)^2) = (fun i => (z i)^3-2*(z i)^2+z i) by
    funext i; ring,show N*(exp V-1) = N*exp V-2*N+N by ring]
  exact q

def threshold (q : ℝ) : ℝ := if 1/3 ≤ q then 1 else 0

lemma rounding {q : ℝ} (h : 0 ≤ q) :
    |threshold q - (2*q-q^2)| ≤ 4*(q*(q-1)^2) := by
  unfold threshold
  split
  next b =>
    rw [show 1-(2*q-q^2) = (q-1)^2 by ring, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [mul_nonneg (show 0 ≤ 4*q-1 by linarith) (sq_nonneg (q-1))]
  next b =>
    rw [zero_sub,abs_neg,abs_of_nonneg (by nlinarith : 0 ≤ 2*q-q^2)]
    have r : 0 ≤ 4*q^2-7*q+2 := by
      nlinarith only [sq_nonneg (q-1/3),show q < 1/3 from lt_of_not_ge b]
    nlinarith only [mul_nonneg h r]

theorem Moments.count (m : Moments z N V) :
    ∃ d : ℕ, (∀ i, i < d ↔ 1/3 ≤ z i) ∧ |(d:ℝ) - N| ≤ 4*(N*(exp V - 1)) := by
  have l : ∃ i, z i < 1/3 :=
    (m.one.summable.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))).exists
  let d := Nat.find l
  have eq (i) : i < d ↔ 1/3 ≤ z i :=
    ⟨fun h => le_of_not_gt (Nat.find_min l h),fun h => lt_of_not_ge fun e =>
      (not_lt_of_ge h) (lt_of_le_of_lt (m.order e) (Nat.find_spec l))⟩
  have s : HasSum (fun i => threshold (z i)) (d:ℝ) := by
    have b : ∀ i ∉ range d, threshold (z i) = 0 := fun i h => by
      simp only [threshold,← eq, if_neg (mt mem_range.mpr h)]
    have c : HasSum (fun i => threshold (z i)) (∑ i ∈ range d, threshold (z i)) :=
      hasSum_sum_of_ne_finset_zero b
    have e : ∑ i ∈ range d, threshold (z i) = (d:ℝ) := by
      calc
        _ = ∑ _i ∈ range d, (1:ℝ) := sum_congr rfl fun i h => by
          exact if_pos ((eq i).mp (mem_range.mp h))
        _ = _ := by simp
    rwa [e] at c
  have u := s.sub ((m.one.mul_left 2).sub m.two)
  rw [show 2*N-N = N by ring] at u
  have v := m.defect.mul_left 4
  refine ⟨d,eq,abs_le.mpr ⟨?_,?_⟩⟩
  · exact hasSum_le (fun i => (abs_le.mp (rounding (m.nn i))).1) v.neg u
  exact hasSum_le (fun i => (abs_le.mp (rounding (m.nn i))).2) u v

end YMCS.Five
end
