import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset Complex
open scoped ComplexConjugate

/-!
# Joint minimization on one nonzero Fourier fiber

Each input block (initial link representative or a noise) has been
divided by its own standard deviation. The forward matrix P includes
that standard deviation. The index r labels both the block and its
alias, and i is a link direction. All products here are finite.
-/

namespace YMCS.FourierMinimum

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def project (P v : ι → κ → ℂ) (i : ι) := ∑ r, P i r * v i r

def lift (P : ι → κ → ℂ) (y : ι → ℂ) (i : ι) (r : κ) := conj (P i r) * y i

def energy (v : ι → κ → ℂ) : ℝ := ∑ i, ∑ r, normSq (v i r)

def covariance (P : ι → κ → ℂ) (i : ι) := ∑ r, normSq (P i r)

omit [Fintype ι] in
theorem normal (P : ι → κ → ℂ) (y : ι → ℂ) (i : ι) :
    project P (lift P y) i = covariance P i * y i := by
  unfold project lift covariance
  rw [ofReal_sum, sum_mul]
  exact sum_congr rfl (fun r _ => by rw [← mul_assoc,mul_conj])

theorem adjoint (P v : ι → κ → ℂ) (y : ι → ℂ) :
    ∑ i, ∑ r, v i r * conj (lift P y i r) = ∑ i, project P v i * conj (y i) := by
  apply sum_congr rfl
  intro i _
  rw [project,sum_mul]
  apply sum_congr rfl
  intro r _
  simp only [lift,map_mul,starRingEnd_self_apply]
  ring

def orthogonal (k y : ι → ℂ) := ∑ i, conj (k i) * y i = 0

theorem perpendicular {P z : ι → κ → ℂ} {k y : ι → ℂ}
    (hy : orthogonal k y) (t : ℂ) (hz : ∀ i, project P z i = t * k i) :
    ∑ i, ∑ r, z i r * conj (lift P y i r) = 0 := by
  rw [adjoint]
  simp_rw [hz,mul_assoc]
  rw [← mul_sum]
  have h := congrArg (conj : ℂ → ℂ) hy
  simp only [map_sum,map_mul,starRingEnd_self_apply,map_zero] at h
  rw [h,mul_zero]

theorem energy_difference (z v : ι → κ → ℂ)
    (hz : ∑ i, ∑ r, z i r * conj (v i r) = 0) :
    energy (z + v) = energy z + energy v := by
  have hr := congrArg Complex.re hz
  simp only [re_sum,zero_re] at hr
  simp only [energy,Pi.add_apply,normSq_add,sum_add_distrib,← mul_sum,hr,mul_zero,add_zero]

theorem positive (z : ι → κ → ℂ) : 0 ≤ energy z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _

theorem definite (z : ι → κ → ℂ) : energy z = 0 ↔ z = 0 := by
  unfold energy
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _)]
  simp only [sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg _), mem_univ,
    forall_true_left,normSq_eq_zero]
  simp [funext_iff]

def feasible (P : ι → κ → ℂ) (k a : ι → ℂ) (v : ι → κ → ℂ) :=
  ∃ t : ℂ, ∀ i, project P v i = a i + t*k i

/-- The only algebraic hypotheses are feasibility of the candidate
and orthogonality of the output force to gradients. -/
theorem minimum {P : ι → κ → ℂ} {k y a : ι → ℂ}
    (hy : orthogonal k y) (fit : feasible P k a (lift P y))
    {v : ι → κ → ℂ} (hv : feasible P k a v) :
    energy v = energy (v - lift P y) + energy (lift P y) ∧
    energy (lift P y) ≤ energy v ∧
    (energy (lift P y) = energy v ↔ v = lift P y) := by
  obtain ⟨t,ht⟩ := fit
  obtain ⟨s,hs⟩ := hv
  have eq (i : ι) : project P (v - lift P y) i = (s-t)*k i := by
    have he : project P (v - lift P y) i = project P v i - project P (lift P y) i := by
      simp [project,mul_sub,sum_sub_distrib]
    rw [he,hs,ht]
    ring
  have result := energy_difference _ _ (perpendicular hy (s-t) eq)
  rw [sub_add_cancel] at result
  refine ⟨result, by linarith [positive (v - lift P y)], ?_⟩
  rw [result,eq_comm,add_eq_right,definite,sub_eq_zero]

def size (h : ι → ℝ) (k : ι → ℂ) := ∑ i, h i * normSq (k i)

def moment (h : ι → ℝ) (k a : ι → ℂ) := ∑ i, h i * conj (k i) * a i

def adjust (h : ι → ℝ) (k a : ι → ℂ) := moment h k a / size h k

def force (h : ι → ℝ) (k a : ι → ℂ) (i : ι) :=
  (h i : ℂ) * (a i - adjust h k a * k i)

theorem size_positive {k : ι → ℂ} {h : ι → ℝ} (hh : ∀ i, 0 < h i)
    (hk : k ≠ 0) : 0 < size h k := by
  have h0 : ∃ i, k i ≠ 0 := by
    by_contra! all
    exact hk (funext all)
  obtain ⟨i,hi⟩ := h0
  exact sum_pos' (fun j _ => mul_nonneg (hh j).le (normSq_nonneg _))
    ⟨i,mem_univ _,mul_pos (hh i) (normSq_pos.mpr hi)⟩

theorem force_orthogonal {k : ι → ℂ} {h : ι → ℝ} (hn : 0 < size h k)
    (a : ι → ℂ) : orthogonal k (force h k a) := by
  have h1 (i : ι) : conj (k i) * force h k a i =
      h i * conj (k i) * a i - ↑(h i * normSq (k i)) * adjust h k a := by
    rw [force,ofReal_mul,normSq_eq_conj_mul_self]
    ring
  unfold orthogonal
  simp_rw [h1]
  rw [sum_sub_distrib, ← sum_mul, ← ofReal_sum]
  change moment h k a - (size h k : ℂ) * adjust h k a = 0
  have hn' : (size h k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
  unfold adjust
  field_simp
  ring

theorem fits {P : ι → κ → ℂ} {h : ι → ℝ} (hc : ∀ i, covariance P i * h i = 1)
    (k a : ι → ℂ) :
    feasible P k a (lift P (force h k a)) := by
  refine ⟨-adjust h k a,fun i => ?_⟩
  rw [normal,force,← mul_assoc,← ofReal_mul,hc,ofReal_one]
  ring

theorem solve {P : ι → κ → ℂ} {k : ι → ℂ} {h : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hc : ∀ i, covariance P i * h i = 1)
    (hk : k ≠ 0) (a : ι → ℂ) :
    let v₀ := lift P (force h k a)
    feasible P k a v₀ ∧ ∀ v, feasible P k a v →
       energy v = energy (v - v₀) + energy v₀ ∧ energy v₀ ≤ energy v ∧
       (energy v₀ = energy v ↔ v = v₀) := by
  have fit := fits hc k a
  exact ⟨fit,fun _ hv => minimum (force_orthogonal (size_positive hh hk) a) fit hv⟩

/-- The finite minimum is the quadratic form of the output force. -/
theorem cost_force {P : ι → κ → ℂ} {k y a : ι → ℂ}
    (hy : orthogonal k y) (fit : feasible P k a (lift P y)) :
    (energy (lift P y) : ℂ) = ∑ i, a i * conj (y i) := by
  have eq := adjoint P (lift P y) y
  simp only [mul_conj,← ofReal_sum] at eq
  obtain ⟨t,ht⟩ := fit
  simp_rw [ht,add_mul,mul_assoc] at eq
  have h := congrArg (conj : ℂ → ℂ) hy
  simp only [map_sum,map_mul,starRingEnd_self_apply,map_zero] at h
  rw [sum_add_distrib, ← mul_sum,h,mul_zero,add_zero] at eq
  exact eq

def face (h : ι → ℝ) (k : ι → ℂ) (i j : ι) : ℝ :=
  h i * h j / size h k

def wedge (k a : ι → ℂ) (i j : ι) : ℂ := k i * a j - k j * a i

theorem face_force {k : ι → ℂ} {h : ι → ℝ} (hn : 0 < size h k)
    (a : ι → ℂ) (i : ι) :
    force h k a i = ∑ j, (face h k j i : ℂ) * conj (k j) * wedge k a j i := by
  have single (j : ι) :
      (face h k j i : ℂ) * conj (k j) * wedge k a j i =
      ↑(h j * normSq (k j)) * (h i * a i / size h k) -
       (h j * conj (k j) * a j) * (h i * k i / size h k) := by
    rw [face,wedge, ofReal_div,ofReal_mul,ofReal_mul,normSq_eq_conj_mul_self]
    ring
  simp_rw [single]
  rw [sum_sub_distrib,← sum_mul,← ofReal_sum,← sum_mul]
  change force h k a i = (size h k : ℂ) * (h i * a i / size h k) -
    moment h k a * (h i * k i / size h k)
  have hn' : (size h k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
  unfold force adjust
  field_simp

def pairing (h : ι → ℝ) (k a : ι → ℂ) (i j : ι) :=
  a i * conj ((face h k j i : ℂ) * conj (k j) * wedge k a j i)

theorem pair_add (h : ι → ℝ) (k a : ι → ℂ) (i j : ι) :
    pairing h k a i j + pairing h k a j i =
    ↑(face h k i j * normSq (wedge k a i j)) := by
  have eq : face h k j i = face h k i j := by simp [face,mul_comm]
  unfold pairing
  rw [eq,ofReal_mul,← mul_conj]
  simp only [wedge,map_mul,map_sub,conj_ofReal,starRingEnd_self_apply]
  ring

theorem gram {P : ι → κ → ℂ} {k : ι → ℂ} {h : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hc : ∀ i, covariance P i * h i = 1)
    (hk : k ≠ 0) (a : ι → ℂ) :
    2 * energy (lift P (force h k a)) =
      ∑ i, ∑ j, face h k i j * normSq (wedge k a i j) := by
  have hn := size_positive hh hk
  have aux : (energy (lift P (force h k a)) : ℂ) =
      ∑ i, ∑ j, pairing h k a i j := by
    rw [cost_force (force_orthogonal hn a) (fits hc k a)]
    apply sum_congr rfl
    intro i _
    rw [face_force hn a i, map_sum, mul_sum]
    rfl
  apply ofReal_inj.mp
  rw [ofReal_mul,ofReal_ofNat,aux,two_mul]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib,pair_add,ofReal_sum]

/-- If a forward alias sends gradients to gradients, the pullback
of a transverse force is transverse on that alias. -/
theorem pullback {p k y r : ι → ℂ} {c : ℂ}
    (maps : ∀ i, r i * p i = c * k i) (hy : orthogonal k y) :
    orthogonal p (fun i => conj (r i) * y i) := by
  unfold orthogonal
  have id (i : ι) : conj (p i) * (conj (r i) * y i) = conj c * (conj (k i) * y i) := by
    rw [← mul_assoc,mul_comm (conj (p i)),← map_mul,maps,map_mul,mul_assoc]
  simp_rw [id]
  rw [← mul_sum, show ∑ i, conj (k i) * y i = 0 from hy,mul_zero]

/-- The scalar shift accounts for the choice of the intermediate
gauge. The projection in the force is invisible on the pulled back
transverse vector. -/
theorem recover {p y a : ι → ℂ} {C h : ι → ℝ}
    (hn : 0 < size h p) (hc : ∀ i, C i * h i = 1)
    (hy : orthogonal p y) {t : ℂ}
    (step : ∀ i, a i = C i * y i + t * p i) :
    force h p a = y := by
  have prod (i : ι) : (h i : ℂ) * (C i : ℂ) = 1 := by
    rw [mul_comm, ← ofReal_mul, hc, ofReal_one]
  have atSite (i : ι) : h i * conj (p i) * a i =
      conj (p i) * y i + ↑(h i * normSq (p i)) * t := by
    rw [step,ofReal_mul,normSq_eq_conj_mul_self]
    linear_combination (conj (p i) * y i) * (prod i)
  have mom : moment h p a = (size h p : ℂ) * t := by
    unfold moment size
    simp_rw [atSite]
    rw [sum_add_distrib,← sum_mul, ← ofReal_sum]
    rw [show ∑ i, conj (p i) * y i = 0 from hy,zero_add]
  have adj : adjust h p a = t := by
    rw [adjust,mom,mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hn.ne')]
  funext i
  rw [force,adj,step,add_sub_cancel_right,← mul_assoc,prod,one_mul]

end

end YMCS.FourierMinimum
