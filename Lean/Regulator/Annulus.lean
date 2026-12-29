import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A real interval and a fixed complex reserve

Apply the maximum principle to z^n f((z+1/z)/2) on a closed
annulus. A complex disk of radius 1/(2n) then costs at most e
times the real bound if the outer budget is 2^n times larger.
-/

namespace YMCS.Annulus
open Complex Set Metric
noncomputable section

def band := {z : ℂ | 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
def J (z : ℂ) := (z+z⁻¹)/2

theorem closed : IsClosed band :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem edge {z : ℂ} (hz : z ∈ frontier band) : ‖z‖ = 1/2 ∨ ‖z‖ = 1 := by
  have h := frontier_subset_closure hz
  rw [closed.closure_eq] at h
  by_contra! hn
  have a : IsOpen {w : ℂ | 1/2 < ‖w‖ ∧ ‖w‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  exact hz.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (a.mem_nhds (x := z) ⟨lt_of_le_of_ne h.1 (Ne.symm hn.1),lt_of_le_of_ne h.2 hn.2⟩)
      (fun _ hx => ⟨hx.1.le,hx.2.le⟩)))

theorem image {z : ℂ} (hz : z ∈ band) : ‖J z‖ ≤ 2 := by
  have hn : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz.1
  have h : ‖z‖⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hn]
    linarith [hz.1]
  rw [J,norm_div]
  norm_num
  have a := norm_add_le z z⁻¹
  rw [norm_inv] at a
  linarith [hz.2]

theorem cover (w : ℂ) : ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ J z = w ∧ ‖z⁻¹‖ ≤ 2*‖w‖+1 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (w^2-1) (n := 2) (by decide)
  have s : ∃ x y : ℂ, x*y = 1 ∧ x+y = 2*w := by
    refine ⟨w+a,w-a,?_,by ring⟩
    rw [← sq_sub_sq,ha]
    ring
  obtain ⟨x,y,hxy,sum⟩ := s
  have b : ∃ z v : ℂ, z*v = 1 ∧ z+v = 2*w ∧ ‖z‖ ≤ 1 := by
    by_cases e : ‖x‖ ≤ 1
    · exact ⟨x,y,hxy,sum,e⟩
    refine ⟨y,x,by rwa [mul_comm],by rwa [add_comm],?_⟩
    have u := congrArg norm hxy
    rw [norm_mul,norm_one] at u
    by_contra! v
    nlinarith [mul_pos (sub_pos.mpr (not_le.mp e)) (sub_pos.mpr v)]
  obtain ⟨z,v,e,g,f⟩ := b
  have nz : z ≠ 0 := left_ne_zero_of_mul_eq_one e
  have n : z⁻¹ = v := inv_eq_of_mul_eq_one_right e
  refine ⟨z,nz,f,by rw [J,n,g]; ring,?_⟩
  rw [n,show v = 2*w - z by rw [← g]; abel]
  have p := norm_sub_le (2*w) z
  rw [norm_mul] at p
  norm_num at p
  linarith

variable {f : ℂ → ℂ} {B E : ℝ} {n : ℕ}

theorem maximum (hd : ∀ w, ‖w‖ ≤ 2 → DifferentiableAt ℂ f w)
    (big : ∀ w, ‖w‖ ≤ 2 → ‖f w‖ ≤ B)
    (small : ∀ t : ℝ, |t| ≤ 1 → ‖f t‖ ≤ E)
    (scale : (1/2:ℝ)^n * B ≤ E) {z : ℂ} (hz : z ∈ band) :
    ‖z^n * f (J z)‖ ≤ E := by
  have bound : Bornology.IsBounded band := isBounded_closedBall.subset
      (show band ⊆ closedBall 0 1 from fun w hw => by simpa [mem_closedBall] using hw.2)
  let F (w : ℂ) := w^n * f (J w)
  have diff : DiffContOnCl ℂ F band := by
    apply DifferentiableOn.diffContOnCl
    rw [closed.closure_eq]
    intro w hw
    have ne : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hw.1)
    have dj : DifferentiableAt ℂ J w :=
      (differentiableAt_id.add (differentiableAt_id.inv ne)).div_const _
    exact ((differentiableAt_id.pow n).mul ((hd _ (image hw)).comp w dj)).differentiableWithinAt
  apply norm_le_of_forall_mem_frontier_norm_le bound diff _ (subset_closure hz)
  intro w hw
  have a := frontier_subset_closure hw
  rw [closed.closure_eq] at a
  unfold F
  rw [norm_mul,norm_pow]
  rcases edge hw with h|h
  · rw [h]
    exact (mul_le_mul_of_nonneg_left (big _ (image a)) (by positivity)).trans scale
  · have j : J w = w.re := by
      rw [J,Complex.inv_eq_conj h,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
      ring
    rw [j,h,one_pow,one_mul]
    exact small _ ((Complex.abs_re_le_norm w).trans_eq h)

def radius (n : ℕ) := (2*(n:ℝ))⁻¹

theorem size (hn : 1 ≤ n) : 0 < radius n ∧ radius n ≤ 1/2 := by
  have ne : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold radius
  constructor
  · positivity
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

theorem raised (hn : 1 ≤ n)
    (hd : ∀ w, ‖w‖ ≤ 2 → DifferentiableAt ℂ f w)
    (big : ∀ w, ‖w‖ ≤ 2 → ‖f w‖ ≤ B)
    (small : ∀ t : ℝ, |t| ≤ 1 → ‖f t‖ ≤ E)
    (scale : (1/2:ℝ)^n * B ≤ E) {w : ℂ} (hw : ‖w‖ ≤ radius n) :
    ‖f w‖ ≤ Real.exp 1 * E := by
  obtain ⟨z,hz,top,h,c⟩ := cover w
  have low : 1/2 ≤ ‖z‖ := by
    have nz := norm_pos_iff.mpr hz
    rw [norm_inv] at c
    have b : ‖z‖⁻¹ ≤ 2 := by linarith [(size hn).2]
    rw [inv_le_iff_one_le_mul₀ nz] at b
    linarith
  have paid : ‖z⁻¹‖^n ≤ Real.exp 1 := by
    have e := (Real.add_one_le_exp (2*radius n))
    have s : (n:ℝ)*(2*radius n) = 1 := by
      have nz : 0 < (n:ℝ) := by exact_mod_cast hn
      unfold radius
      field_simp
    rw [← s,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  rw [← h,show f (J z) = z⁻¹^n * (z^n * f (J z)) by
    rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ hz,one_pow,one_mul],norm_mul,norm_pow]
  exact mul_le_mul paid (maximum hd big small scale ⟨low,top⟩)
    (norm_nonneg _) (Real.exp_pos _).le

theorem derivatives (hn : 1 ≤ n)
    (hd : ∀ w, ‖w‖ ≤ 2 → DifferentiableAt ℂ f w)
    (big : ∀ w, ‖w‖ ≤ 2 → ‖f w‖ ≤ B)
    (small : ∀ t : ℝ, |t| ≤ 1 → ‖f t‖ ≤ E)
    (scale : (1/2:ℝ)^n * B ≤ E) (k : ℕ) :
    ‖iteratedDeriv k f 0‖ ≤ k.factorial * (Real.exp 1 * E) * (2*(n:ℝ))^k := by
  have a : DiffContOnCl ℂ f (ball 0 (radius n)) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    have h := closure_ball_subset_closedBall hw
    rw [mem_closedBall,dist_zero_right] at h
    exact (hd w (by linarith [(size hn).2])).differentiableWithinAt
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (size hn).1 a
    (fun w hw => raised hn hd big small scale
      (by rw [mem_sphere,dist_zero_right] at hw; exact hw.le))
  simpa only [radius,inv_pow,div_inv_eq_mul] using h

open Asymptotics Topology

theorem quadratic (hn : 1 ≤ n)
    (hd : ∀ w, ‖w‖ ≤ 2 → DifferentiableAt ℂ f w)
    (big : ∀ w, ‖w‖ ≤ 2 → ‖f w‖ ≤ B)
    (small : ∀ t : ℝ, |t| ≤ 1 → ‖f t‖ ≤ E)
    (scale : (1/2:ℝ)^n * B ≤ E)
    (z : f 0 = 0) (first : HasDerivAt f 0 0) {t : ℝ} (ht : |t| ≤ 1) :
    ‖f t‖ ≤ Real.exp 1 * E * (|t|/radius n)^2 := by
  have h := size hn
  by_cases a : |t| < radius n
  · have diff : DifferentiableOn ℂ f (ball 0 (radius n)) := by
      intro w hw
      rw [mem_ball,dist_zero_right] at hw
      exact (hd w (by linarith [h.2])).differentiableWithinAt
    have mp : MapsTo f (ball 0 (radius n)) (closedBall (f 0) (Real.exp 1 * E)) := by
      intro w hw
      rw [mem_closedBall,z,dist_zero_right]
      exact raised hn hd big small scale (mem_ball_zero_iff.mp hw).le
    have zero : (fun x => f x - f 0) =o[𝓝 (0 : ℂ)] (fun w => ‖w - 0‖ ^ 1) := by
      simpa using first.isLittleO.norm_right
    have m : (t : ℂ) ∈ ball 0 (radius n) := by simpa [mem_ball] using a
    have e := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO diff mp zero m
    simpa [z] using e
  · have pos : 0 ≤ E := (norm_nonneg _).trans (small t ht)
    have one : 1 ≤ |t| / radius n := (one_le_div h.1).mpr (le_of_not_gt a)
    exact (small t ht).trans
      ((le_mul_of_one_le_left pos (Real.one_le_exp zero_le_one)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one)))

end
end YMCS.Annulus
