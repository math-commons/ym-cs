import SignedFiveRate
/-! A quantitative all-parity estimate, linear in the change of physical length. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {w D : Mesh 1 → ℕ}

lemma rate_after_even (k : ℤ) (h : L ∈ sizes) (a : narrow L w)
    (v : Tiny (approach thermalNode L) id D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L, Even (o.sides 2).val →
      ChangeAt w D k (C * (o.a * D (stretch o 1))) (stretch o 1) := by
  obtain ⟨A,r,b⟩ := even_rate k h (next_narrow a) (jump_tiny v)
  obtain ⟨B,t,f⟩ := even_rate k h (next_narrow a) (one_tiny L)
  refine ⟨2*A+B,by positivity,?_⟩
  filter_upwards [b,f] with o U V y
  by_cases j : D (stretch o 1) = 0
  · exact change_mono (zero_change k _ w j) (by rw [j];simp)
  intro N F g
  rw [stretch_twice]
  have u := U y N F g
  have z := V y N F g
  rw [norm_sub_rev] at z
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add u z).trans ?_)
  simp only [Nat.cast_add,Nat.cast_one]
  exact bound_cost r t o.pos _ j

/-- The constant works for every bounded complex test of the permitted width.
No smoothness of the test, real-valuedness or spectral gap is assumed. -/
theorem all_rate (k : ℤ) (h : L ∈ sizes) (a : narrow L w)
    (v : Tiny (approach thermalNode L) id D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ChangeAt w D k (C * (o.a * D o)) o := by
  obtain ⟨A,r,b⟩ := even_rate k h a v
  obtain ⟨B,t,f⟩ := rate_after_even k h a v
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [b,(prev_tends h).eventually f] with o u x
  have a₀ := o.pos
  by_cases p : Even (o.sides 2).val
  · exact change_mono (u p) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨m,q⟩ := (Nat.even_or_odd (o.sides 2).val).resolve_left p
  have y := o.counts 2
  have g : 2 < (o.sides 2).val := by omega
  have z := prev_time o g
  have j := x ⟨m,by omega⟩
  rw [after_prev o g] at j
  exact change_mono j (mul_le_mul_of_nonneg_right (show B ≤ A+B by linarith)
    (show 0 ≤ o.a * (D o:ℝ) by positivity))

end YMCS.Marked.Shell.LocalPhase
end
