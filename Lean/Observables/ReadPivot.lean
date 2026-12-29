import TwoReadFirst

/-!
# Choose one time near the supremum of a bounded coordinate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.InfiniteBox.Cylinder
variable {U T K H C δ ε : ℝ} {f : ℝ → ℂ} {j d : ℕ}
variable {F : ℕ → ℝ → ℂ} {A S : Finset ℕ} {P : Finset ℝ}

def Pivot (U : ℝ) (f : ℝ → ℂ) (s : ℝ) (a : ℝ → ℂ) :=
  U ≤ s ∧ ∀ t, U ≤ t → ‖a t‖ ≤ 2 ∧ f t = a t*f s

lemma pivot_exists (b : ∀ t, U ≤ t → ‖f t‖ ≤ K) :
    ∃ s a, Pivot U f s a := by
  let B := (fun t => ‖f t‖) '' Set.Ici U
  have e : BddAbove B := ⟨K,by rintro _ ⟨t,p,rfl⟩;exact b _ p⟩
  have v (t) (p : U ≤ t) : ‖f t‖ ≤ sSup B :=
    le_csSup e (show ‖f t‖ ∈ B from ⟨t,p,rfl⟩)
  by_cases y : 0 < sSup B
  · obtain ⟨w,⟨s,p,rfl⟩,z⟩ := exists_lt_of_lt_csSup
      (show B.Nonempty from ⟨_,U,Set.mem_Ici.mpr le_rfl,rfl⟩) (half_lt_self y)
    have u : 0 < ‖f s‖ := (half_pos y).trans z
    refine ⟨s,fun t => f t / f s,p,fun t q => ⟨?_,(div_mul_cancel₀ _ (norm_pos_iff.mp u)).symm⟩⟩
    rw [norm_div,div_le_iff₀ u]
    exact (v t q).trans (by linarith only [z])
  refine ⟨U,fun _ => 0,le_rfl,fun t q => ⟨by norm_num,?_⟩⟩
  rw [zero_mul]
  exact norm_le_zero_iff.mp ((v t q).trans (not_lt.mp y))

def reduceAt (F : ℕ → ℝ → ℂ) (s : ℝ) (a : ℝ → ℂ) (k : ℕ) (t : ℝ) :=
  F k t - a t * F k s

def evalAt (S : Finset ℕ) (F : ℕ → ℝ → ℂ) (c : ℕ → ℂ) (t : ℝ) :=
  ∑ i ∈ S, F i t * c i

lemma reduce_eval {a : ℝ → ℂ} {s : ℝ} (x : j ∉ S)
    (p : Pivot U (F j) s a) (c : ℕ → ℂ) (h : U ≤ T) :
    evalAt S (reduceAt F s a) c T =
      evalAt (insert j S) F c T - a T * evalAt (insert j S) F c s := by
  simp only [evalAt,reduceAt,sum_insert x,(p.2 T h).2,sub_mul,sum_sub_distrib,
    mul_add,Finset.mul_sum,mul_assoc]
  ring

#print axioms pivot_exists
#print axioms reduce_eval

end YMCS.Marked.InfiniteBox.Cylinder
