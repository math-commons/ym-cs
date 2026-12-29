import RootIteration

open Matrix Finset Filter Topology
open scoped Classical
namespace YMCS.Jacobian
noncomputable section
open AbsoluteSeries SpatialCost KernelRows
variable {I M : Type} [Fintype I] [AddCommMonoid M]
  {g : Geometry I M} {X Y Z : Matrix I I (A M)} {q e : ℝ}

theorem converge (h : Rows g X q) (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    ∃ L, Tendsto (approx X) atTop (𝓝 L) ∧ Rows g L q := by
  obtain ⟨L,s,b⟩ := KernelRows.series
    ((hasSum_geometric_of_lt_one lo (by linarith : q < 1)).mul_left ((1/2)*q))
    (speed h lo hi)
  refine ⟨L,?_,mono b ?_⟩
  · have t := s.tendsto_sum_nat
    simp only [sum_range_sub,show approx X 0 = 0 from rfl,sub_zero] at t
    exact t
  have f : (1-q)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-q)]
    linarith
  exact (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (1/2)*q)).trans (by linarith)

theorem square [DecidableEq I] {L : Matrix I I (A M)}
    (t : Tendsto (approx X) atTop (𝓝 L)) : (1-L)*(1-L) = 1-X := by
  have y := t.comp (tendsto_add_atTop_nat 1)
  have z : Tendsto (fun n => approx X (n+1)) atTop (𝓝 ((1/2:ℝ) • (X + L*L))) :=
    tendsto_const_nhds.smul (tendsto_const_nhds.add (t.mul t))
  have e := tendsto_nhds_unique y z
  have w : L+L = X + L*L := by
    calc
      _ = (2:ℝ) • L := (two_smul _ L).symm
      _ = _ := by conv_lhs => rw [e,smul_smul]; norm_num
  rw [sub_mul,one_mul,mul_sub,mul_one]
  rw [show X = L+L-L*L from eq_sub_of_add_eq w.symm]
  abel

lemma adjoint (a : Xᵀ * Y = Y * X) (n : ℕ) :
    (approx X n)ᵀ * Y = Y * approx X n := by
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    rw [approx,transpose_smul,smul_mul_assoc,mul_smul_comm,transpose_add,transpose_mul,
      add_mul,mul_add,a,mul_assoc,ih,← mul_assoc,ih,mul_assoc]

end
end YMCS.Jacobian
