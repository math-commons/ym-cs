import StationaryDisk

open Filter Finset Topology
open scoped Classical NNReal
namespace YMCS.ImplicitRows
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    (A : I → Series J) (N : I → Series (I ⊕ J)) (T : J → Series J)

def readRows (u : Value (J →₀ ℕ)) (F : I → Series J) (i : I) := evaluate u (F i)

def Solves (u : Value (J →₀ ℕ)) (v : I → ℂ) :=
  ∀ i, v i = evaluate u (A i) + readAt (Sum.elim v (readRows u T)) (N i)

variable {p q hr A N T}
lemma small_read {b : ℝ} {F : I → Series J} (e : Rows p q hr b F) (u : Value (J →₀ ℕ))
    (i : I) : ‖readRows u F i‖ ≤ b :=
  (contract _ _).trans (row_norm _ _ _ _ e i)

theorem solve_read (a : Small p q hr A N T) {X : I → Series J}
    (h : Rows p q hr (1/2) X) (e : step A N T X = X) (u : Value (J →₀ ℕ)) :
    Solves A N T u (readRows u X) := by
  let f := Sum.elim (readRows u X) (readRows u T)
  have b : ∀ j, ‖f j‖ ≤ 1 := by
    rintro (i|j)
    · exact (small_read h u i).trans (by norm_num)
    exact (small_read a.external u j).trans (by norm_num)
  intro i
  have r : readRows u X i = evaluate u (step A N T X i) := by rw [e]; rfl
  rw [r,step,map_add,read_eq _ b]
  refine congrArg (_ + ·) (AbsoluteComposition.eval q hr Set.univ (Sum.elim p q)
    (N i) _ (fun _ => Set.mem_univ _) (fun j =>
      (joins a.external h j).trans (by norm_num)) u _ ?_)
  intro j
  rw [Occurrence.point]
  cases j <;> rfl

theorem unique [Fintype I] (a : Small p q hr A N T) (u : Value (J →₀ ℕ))
    {v z : I → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1/2) (hz : ∀ i, ‖z i‖ ≤ 1/2)
    (s : Solves A N T u v) (t : Solves A N T u z) : v = z := by
  have b : ∀ i, ‖Sum.elim v (readRows u T) i‖ ≤ 1/2 := by
    rintro (i|j)
    · exact hv i
    exact small_read a.external u j
  have c : ∀ i, ‖Sum.elim z (readRows u T) i‖ ≤ 1/2 := by
    rintro (i|j)
    · exact hz i
    exact small_read a.external u j
  have d : ∀ i, ‖Sum.elim v (readRows u T) i - Sum.elim z (readRows u T) i‖ ≤ ‖v-z‖ := by
    rintro (i|j)
    · exact norm_le_pi_norm (v-z) i
    simp
  have k : ‖v-z‖ ≤ 1/2*‖v-z‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro i
    rw [Pi.sub_apply,s i,t i,add_sub_add_left_eq_sub]
    exact (read_lip (N i) b c (norm_nonneg _) d).trans
      (by nlinarith [row_norm _ _ _ _ a.nonlinear i,norm_nonneg (v-z)])
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

end
end YMCS.ImplicitRows
