import SignedFiveSuffix
/-! After a prefix is removed the remaining marks satisfy the same condition. -/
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


variable {ι : Type} {S A B : Finset ι} {u : ι → ℕ} {w s d y a b n j : ℕ}

lemma FitsRow.after (v : FitsRow S u w d) (t : b ≤ d) :
    FitsRow (late S u b) (fun i => u i-b) w (d-b) := by
  intro y h
  have e : late (late S u b) (fun i => u i-b) y = late S u (b+y) := by
    ext i
    simp only [late,mem_filter]
    constructor
    · rintro ⟨⟨a,z⟩,p⟩
      exact ⟨a,by omega⟩
    rintro ⟨a,z⟩
    exact ⟨⟨a,by omega⟩,by omega⟩
  rw [e]
  have q := v (b+y) (by omega)
  omega

lemma FitsRow.ends (v : FitsRow S u w d) (p : 0 < w) : early S u d = S := by
  refine filter_true_of_mem ?_
  intro x b
  have y := v.in_bounds p x b
  omega

lemma split_pay (S : Finset ι) (u : ι → ℕ) (b w : ℕ) :
    w*(early S u b).card + w*(late S u b).card = w*S.card :=
  by rw [← Nat.mul_add,partition_size]

lemma split_prod (S : Finset ι) (u : ι → ℕ) (b : ℕ) (g : ι → ℝ) :
    (∏ x ∈ early S u b, g x)*(∏ x ∈ late S u b, g x) = ∏ x ∈ S, g x := by
  simpa only [early,late,not_lt] using prod_filter_mul_prod_filter_not S (fun i => u i < b) g

end YMCS.Marked.Shell.LocalPhase
end
