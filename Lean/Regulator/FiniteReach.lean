import SpectralRoot

open Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.HighForm.Series

variable {I E Y : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace Y]

abbrev Vec (I E : Type*) := PiLp 2 (fun _ : I => E)

def Reach (P : I → Y) (A : Vec I E →ₗ[ℝ] Vec I E) (L : ℝ) :=
  ∀ (x : Vec I E) (i : I), (∀ j, dist (P i) (P j) ≤ L → x j = 0) → (A x) i = 0

variable {P : I → Y} {L : ℝ} {A : Vec I E →ₗ[ℝ] Vec I E} {m K α : ℝ}
  (a : Reach P A L) (nL : 0 ≤ L)

include a nL in
lemma step_reach (K : ℝ) : Reach P (step A K) L := by
  intro x i h
  rw [step,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,PiLp.sub_apply,
    PiLp.smul_apply,a x i h,h i (by rw [dist_self]; exact nL),smul_zero,sub_zero]

include a nL in
lemma pow_reach (K : ℝ) (n : ℕ) : Reach P (step A K ^ n) (n*L) := by
  induction n with
  | zero =>
    intro x i h
    rw [pow_zero,Module.End.one_apply]
    exact h i (by simp)
  | succ n ih =>
    intro x i h
    rw [pow_succ',Module.End.mul_apply]
    apply step_reach a nL K
    intro j e
    refine ih x j fun k t => h k ?_
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (dist_triangle _ (P j) _).trans (add_le_add e t)

variable [DecidableEq I]

lemma split_vec (v : Vec I E) :
    ∑ j : I, (PiLp.single 2 j (v j) : Vec I E) = v := by
  apply PiLp.ext
  intro i
  have e := map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : I => E) i)
    (fun j => PiLp.single 2 j (v j)) univ
  simp only [PiLp.proj_apply,PiLp.single_apply] at e
  exact e.trans (by simp)

include a nL in
lemma vanishes (i j : I) (x : E) (K : ℝ) (n : ℕ)
    (d : n * L < dist (P i) (P j)) :
    (piece A K n (PiLp.single 2 j x)) i = 0 := by
  have f (t : I) (h : dist (P i) (P t) ≤ n * L) : (PiLp.single 2 j x : Vec I E) t = 0 := by
    have z : t ≠ j := by rintro rfl; linarith
    rw [PiLp.single_apply,if_neg z]
  rw [piece,LinearMap.smul_apply,PiLp.smul_apply,pow_reach a nL K n _ i f,smul_zero]

end YMCS.HighForm.Series
end
