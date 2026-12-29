import CutVariance

/-!
# Thermal mass outside a band from a moving family of cut effects
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] {n r : ℕ} {p : ι → ℝ}
  {P F D : ι → Matrix (Fin n) (Fin n) ℂ}
  {A : Matrix (Fin n) (Fin n) ℂ} {c v ε : ℝ} {w : ℕ → ℝ}

def entries (A : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) : ℝ :=
  if h : i < n then (A ⟨i,h⟩ ⟨i,h⟩).re else 0

lemma entries_fin (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    entries A i.val = (A i i).re := by simp [entries]

lemma diagonal_budget (a : A.PosSemidef) (b : (1-A).PosSemidef) (t : A.trace.re ≤ r) :
    TrialWeights (entries A) r := by
  have u (i : ℕ) : entries A i ∈ Set.Icc (0:ℝ) 1 := by
    unfold entries
    split
    next h =>
      have s := (Complex.nonneg_iff.mp (b.diag_nonneg (i:=⟨i,h⟩))).1
      rw [Matrix.sub_apply,one_apply_eq,Complex.sub_re,Complex.one_re] at s
      exact ⟨(Complex.nonneg_iff.mp a.diag_nonneg).1,by linarith⟩
    exact ⟨le_rfl,one_pos.le⟩
  refine ⟨u,fun m => ?_⟩
  have l : ∑ i ∈ range n, entries A i ≤ r := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [entries_fin,Matrix.trace,Matrix.diag_apply,Complex.re_sum] using t
  rcases le_total m n with h|h
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => (u i).1)).trans l
  have z : ∑ i ∈ range n, entries A i = ∑ i ∈ range m, entries A i :=
    sum_subset (range_mono h) fun i _ e => dif_neg (mt mem_range.mpr e)
  exact z ▸ l

def diagLaw (n : ℕ) (w : ℕ → ℝ) := diagonal (fun i : Fin n => (w i.val : ℂ))

lemma diag_mass (n : ℕ) (w : ℕ → ℝ) :
    (diagLaw n w).trace.re = ∑ i ∈ range n, w i := by
  simp only [diagLaw,trace_diagonal,Complex.re_sum,Complex.ofReal_re,Fin.sum_univ_eq_sum_range]

lemma diag_pair (A : Matrix (Fin n) (Fin n) ℂ) (w : ℕ → ℝ) :
    (A*diagLaw n w).trace.re = ∑ i ∈ range n, entries A i * w i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => entries A i * w i)]
  simp only [Matrix.trace,diag_apply,Complex.re_sum,diagLaw,mul_diagonal,entries_fin,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- Use a common eigenbasis only for the average thermal density.
No local simultaneous diagonalization is assumed. -/
structure Ordered (p : ι → ℝ) (F : ι → Matrix (Fin n) (Fin n) ℂ) (w : ℕ → ℝ) : Prop where
  basis : avg p F = diagLaw n w
  unit : ∑ i ∈ range n, w i = 1
  nn : ∀ i, 0 ≤ w i
  down : Antitone w

theorem Cover.head (s : Cover p P F D c r) (o : Ordered p F w) (h : r ≤ n)
    (b : fluct p P ≤ v) :
    1 - bill p P D c v ≤ ∑ i ∈ range r, w i := by
  have a := diagonal_budget (avg_psd s.law s.positive) (avg_effect s.law s.bounded) s.budget
  have t := s.loss b
  rw [o.basis,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,diag_mass,o.unit,
    diag_pair] at t
  exact le_trans (by linarith only [t]) (trial_sum a o.nn o.down h)

theorem Cover.tail (s : Cover p P F D c r) (o : Ordered p F w) (h : r ≤ n)
    (b : fluct p P ≤ v) :
    ∑ i ∈ range (n-r), w (r+i) ≤ bill p P D c v := by
  have z := sum_range_add w r (n-r)
  rw [Nat.add_sub_of_le h,o.unit] at z
  linarith only [z,s.head o h b]

#print axioms entries_fin
#print axioms diagonal_budget
#print axioms diag_mass
#print axioms diag_pair
#print axioms Cover.head
#print axioms Cover.tail

end YMCS.Five.Exterior.Slab.Integrated
