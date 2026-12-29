import TorusStressCap
/-! The aggregate excited weight at every later integer time is bounded by the same reference-time trace. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}

def rawTail (k : ℤ) (q : Mesh 1) (d n : ℕ) :=
  ∑' i, unitWeight (direct k q) (i+d) ^ n

variable {d : ℕ} {μ : ℝ} {q : Mesh 1}

lemma raw_split (k : ℤ) (q : Mesh 1) (d : ℕ) (p : 2 ≤ n) :
    (∑ i ∈ range d, unitWeight (direct k q) i ^ n) + rawTail k q d n = rawMass k q n :=
  (normalize_sum (direct_list k q) p).summable.sum_add_tsum_nat_add d

lemma raw_trapped (k : ℤ) (q : Mesh 1) (d : ℕ) (p : 2 ≤ n) :
    rawTail k q d n ≤ rawMass k q n ∧ rawMass k q n ≤ d + rawTail k q d n := by
  rw [← raw_split k q d p]
  constructor
  · exact le_add_of_nonneg_left (sum_nonneg fun i _ => pow_nonneg (direct_bounds k q i).1 _)
  apply add_le_add_left
  have b := sum_le_sum (s:=range d) fun i _ =>
    pow_le_one₀ (direct_bounds k q i).1 (direct_bounds k q i).2 (n:=n)
  simpa using b

lemma direct_tail_le (k : ℤ) (q : Mesh 1) (d : ℕ) (a : suppressed k d μ q) (i : ℕ) :
    unitWeight (direct k q) (i+d) ≤ exp (-μ*q.a) :=
  (div_le_iff₀ (direct_list k q).top).mpr
    (((direct_list k q).2.1 (Nat.le_add_left d i)).trans a)

theorem raw_later (a : suppressed k d μ q) (n : ℕ) :
    rawTail k q d (q.ref.val+n) ≤ rawMass k q q.ref.val * exp (-μ*(q.a*n)) := by
  have b (j : ℕ) (p : 2 ≤ j) :
      Summable (fun i => unitWeight (direct k q) (i+d) ^ j) :=
    (summable_nat_add_iff d).mpr (normalize_sum (direct_list k q) p).summable
  have c := b _ q.ref_count
  have r := (raw_trapped k q d q.ref_count).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r (exp_pos _).le)
  rw [show -μ*(q.a*n) = (n:ℝ)*(-μ*q.a) by ring,exp_nat_mul]
  refine hasSum_le (fun i => ?_) (b _ (q.ref_count.trans (Nat.le_add_right _ _))).hasSum
    (c.hasSum.mul_right _)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (direct_bounds k q _).1
    (direct_tail_le k q d a i) _) (pow_nonneg (direct_bounds k q _).1 _)

end YMCS.Marked.Stress
end
