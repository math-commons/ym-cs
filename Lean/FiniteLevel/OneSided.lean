import SpectatorCone
/-!
# Extrapolation from one side
Eliminate one possibly repeated node by a squared difference. The remaining
sequence still satisfies the spectator inequalities. No inverse spacing enters.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset
variable {ι : Type} {ε b : ℝ}

lemma step_bound {F : ℕ → ℝ} (u : 0 ≤ b) (v : b ≤ 1) {n : ℕ}
    (h : |F n| ≤ ε) (k : |F (n+1)| ≤ ε) : |step b F n| ≤ 2*ε := by
  have e : |b * F n| ≤ |F n| := by
    rw [abs_mul,abs_of_nonneg u]
    exact mul_le_of_le_one_left (abs_nonneg _) v
  exact (abs_sub _ _).trans (by linarith)

lemma step_atoms (s : Finset ι) (a z : ι → ℝ) (b : ℝ) (P : ℕ → ℝ) :
    step b (fun j => atoms s a z j - P j) =
        fun j => atoms s (fun i => a i * (z i - b)) z j - step b P j := by
  funext n
  unfold step
  have h : atoms s a z (n+1) - b * atoms s a z n =
      atoms s (fun i => a i * (z i - b)) z n := by
    unfold atoms
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ]
    ring
  linarith

theorem below_atoms (s : Finset ι) (a z : ι → ℝ) (u : ∀ i ∈ s, 0 ≤ z i)
    (v : ∀ i ∈ s, z i ≤ 1) {P : ℕ → ℝ} (p : Spectator P) (e : 0 ≤ ε)
    (h : ∀ j < 2*s.card, |atoms s a z j - P j| ≤ ε) (n : ℕ) :
    atoms s a z n - P n ≤ 3^n*ε := by
  induction s using Finset.induction_on generalizing a P ε n with
  | empty =>
    simp only [atoms,sum_empty,zero_sub]
    exact (neg_nonpos.mpr (p.nn n)).trans (by positivity)
  | @insert i s hi ih =>
    let F := fun j => atoms (insert i s) a z j - P j
    have l := u i (mem_insert_self ..)
    have r := v i (mem_insert_self ..)
    rw [card_insert_of_notMem hi] at h
    have g (j : ℕ) (hj : j < 2*s.card+1) : |step (z i) F j| ≤ 2*ε :=
      step_bound l r (h j (by omega)) (h (j+1) (by omega))
    let c := fun x => a x * (z x - z i) * (z x - z i)
    have eq (m : ℕ) : second (z i) F m = atoms s c z m - second (z i) P m := by
      unfold second F
      rw [step_atoms,step_atoms]
      simp [atoms,sum_insert hi,c]
    have init (j : ℕ) (hj : j < 2*s.card) :
        |atoms s c z j - second (z i) P j| ≤ 4*ε := by
      rw [← eq]
      have y := step_bound l r (g j (by omega)) (g (j+1) (by omega))
      unfold second
      linarith
    have next (j : ℕ) : step (z i) (step (z i) F) j ≤ 3^j*(4*ε) := by
      rw [← second,eq]
      exact ih c (fun x hx => u _ (mem_insert_of_mem hx))
        (fun x hx => v _ (mem_insert_of_mem hx)) (p.next _) (by positivity) init j
    have mul {x y : ℝ} (m : x ≤ y) (w : 0 ≤ y) : z i * x ≤ y :=
      (mul_le_mul_of_nonneg_left m l).trans (mul_le_of_le_one_left w r)
    suffices F n ≤ 3^n * ε ∧ step (z i) F n ≤ 3^n * (2*ε) from this.1
    induction n with
    | zero =>
      simp only [pow_zero,one_mul]
      exact ⟨le_of_abs_le (h 0 (by omega)),le_of_abs_le (g 0 (by omega))⟩
    | succ m hm =>
      have f := mul hm.1 (by positivity)
      have t := mul hm.2 (by positivity)
      have j := next m
      have k := hm.2
      rw [step] at j k
      rw [pow_succ]
      constructor <;> linarith

#print axioms step_bound
#print axioms step_atoms
#print axioms below_atoms

end FiveBox
end YMCS.Marked.FiniteLevel
