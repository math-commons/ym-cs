import MeshSamples

namespace YMCS.MeshCauchy
open Complex Metric Finset
variable {X Y : Type*} {F G : X → ℂ → ℂ}

/-- A scalar family bounded on a single complex disk. The index can
include the grid, the orbit, and the mesh point. -/
def Uniform (F : X → ℂ → ℂ) : Prop :=
  ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ x z, ‖z‖ ≤ r →
    DifferentiableAt ℂ (F x) z ∧ ‖F x z‖ ≤ M

theorem Uniform.bounded (u : Uniform F) : ∃ M : ℝ, 0 < M ∧ ∀ x, ‖F x 0‖ ≤ M := by
  obtain ⟨r,M,h,p,b⟩ := u
  exact ⟨M,p,fun x => (b x 0 (by simpa using h.le)).2⟩

theorem Uniform.restrict (u : Uniform F) (p : Y → X) : Uniform (fun y => F (p y)) := by
  obtain ⟨r,M,h,a,b⟩ := u
  exact ⟨r,M,h,a,fun y => b (p y)⟩

theorem const {b : ℝ} {f : X → ℂ} (h : ∀ x, ‖f x‖ ≤ b) :
    Uniform (fun x _ => f x) :=
  ⟨1,1+|b|,one_pos,by positivity,fun x _ _ => ⟨differentiableAt_const _,(h x).trans
    ((le_abs_self b).trans (le_add_of_nonneg_left zero_le_one))⟩⟩

theorem scalar (c : ℂ) : Uniform (X := X) (fun _ _ => c) :=
  const (b := ‖c‖) (fun _ => le_rfl)

theorem Uniform.add (u : Uniform F) (v : Uniform G) :
    Uniform (fun x z => F x z + G x z) := by
  obtain ⟨r,M,h,a,b⟩ := u
  obtain ⟨s,N,i,c,d⟩ := v
  refine ⟨min r s,M+N,lt_min h i,by positivity,?_⟩
  intro x z p
  obtain ⟨e,f⟩ := b x z (le_min_iff.mp p).1
  obtain ⟨g,k⟩ := d x z (le_min_iff.mp p).2
  exact ⟨e.add g,(norm_add_le _ _).trans (add_le_add f k)⟩

theorem Uniform.mul (u : Uniform F) (v : Uniform G) :
    Uniform (fun x z => F x z * G x z) := by
  obtain ⟨r,M,h,a,b⟩ := u
  obtain ⟨s,N,i,c,d⟩ := v
  refine ⟨min r s,M*N,lt_min h i,by positivity,?_⟩
  intro x z p
  obtain ⟨e,f⟩ := b x z (le_min_iff.mp p).1
  obtain ⟨g,k⟩ := d x z (le_min_iff.mp p).2
  exact ⟨e.mul g,(norm_mul _ _).le.trans (mul_le_mul f k (norm_nonneg _) a.le)⟩

theorem Uniform.neg (u : Uniform F) : Uniform (fun x z => -F x z) := by
  simpa using (scalar (-1)).mul u

theorem Uniform.sub (u : Uniform F) (v : Uniform G) :
    Uniform (fun x z => F x z - G x z) := by simpa [sub_eq_add_neg] using u.add v.neg

theorem Uniform.pow (u : Uniform F) (n : ℕ) : Uniform (fun x z => F x z ^ n) := by
  induction n with
  | zero => simpa using scalar (X := X) 1
  | succ n ih => simpa only [pow_succ] using ih.mul u

theorem finite_sum {ι : Type*} [Fintype ι] (f : X → ℂ → ι → ℂ)
    (u : ∀ i, Uniform (fun x z => f x z i)) :
    Uniform (fun x z => ∑ i, f x z i) := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using scalar (X := X) 0
  | @insert i s h ih => simpa only [sum_insert h] using (u i).add ih

theorem finite_prod {ι : Type*} [Fintype ι] (f : X → ℂ → ι → ℂ)
    (u : ∀ i, Uniform (fun x z => f x z i)) :
    Uniform (fun x z => ∏ i, f x z i) := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using scalar (X := X) 1
  | @insert i s h ih => simpa only [prod_insert h] using (u i).mul ih

end YMCS.MeshCauchy
