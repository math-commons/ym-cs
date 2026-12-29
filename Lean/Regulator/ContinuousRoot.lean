import SpectralRoot
import Mathlib.Analysis.Normed.Group.FunctionSeries
open Filter
open scoped Topology
namespace YMCS.HighForm.Series
noncomputable section
variable {E Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Z] {m K : ℝ}

omit [FiniteDimensional ℝ E] in
lemma cont_powers {T : Z → E →ₗ[ℝ] E} (a : ∀ x : Z → E, Continuous x →
    Continuous (fun z => T z (x z))) {u : Z → E} (hu : Continuous u) (K : ℝ) (n : ℕ) :
    Continuous (fun z => (step (T z) K ^ n) (u z)) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply]
    exact ih.sub (continuous_const.smul (a _ ih))

/-- Continuous dependence of the positive inverse square root, with
no choice of continuous eigenvectors and no simplicity hypothesis. -/
theorem continuous_root [CompactSpace Z] {T : Z → E →ₗ[ℝ] E}
    (h : ∀ z, (T z).IsSymmetric)
    (a : ∀ x : Z → E, Continuous x → Continuous (fun z => T z (x z)))
    (b : ∀ z, Bounds (T z) m K) (p : 0 < m) (k : 0 < K)
    {u : Z → E} (hu : Continuous u) :
    Continuous (fun z => root (h z) (u z)) := by
  let B := K+m
  have q : 0 < B := add_pos k p
  have s : m ≤ B := le_add_of_nonneg_left k.le
  have t (z) : Bounds (T z) m B := fun v =>
    ⟨(b z v).1,(b z v).2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right p.le) (sq_nonneg _))⟩
  obtain ⟨D,d⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have j (n : ℕ) : Continuous (fun z => piece (T z) B n (u z)) :=
    continuous_const.smul (cont_powers a hu B n)
  have v := ((summable_geometric_of_lt_one (low q s) (below p q)).mul_left
    (Real.sqrt B)⁻¹).mul_right D
  have c := continuous_tsum j v (fun n z => (piece_bound (h z) (t z) q s (u z) n).trans
    (mul_le_mul_of_nonneg_left (d z (Set.mem_univ z))
      (mul_nonneg (by positivity) (pow_nonneg (low q s) _))))
  exact c.congr fun z => (expansion (h z) (t z) p q (u z)).tsum_eq

end
end YMCS.HighForm.Series
