import PrincipalDisk

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

/-- A real lower bound, including reality of a complex center value. -/
def Floor (c : ℂ) (a : ℝ) := ∃ t : ℝ, a ≤ t ∧ c = t
namespace Floor
variable {a b : ℝ} {c d : ℂ}

theorem add (u : Floor c a) (v : Floor d b) : Floor (c+d) (a+b) := by
  obtain ⟨t,h,rfl⟩ := u
  obtain ⟨s,g,rfl⟩ := v
  exact ⟨_,add_le_add h g,(Complex.ofReal_add _ _).symm⟩

theorem mul (u : Floor c a) (v : Floor d b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Floor (c*d) (a*b) := by
  obtain ⟨t,h,rfl⟩ := u
  obtain ⟨s,g,rfl⟩ := v
  exact ⟨_,mul_le_mul h g hb (ha.trans h),(Complex.ofReal_mul _ _).symm⟩

theorem mul₀ (u : Floor c 0) (v : Floor d 0) : Floor (c*d) 0 := by
  simpa using u.mul v le_rfl le_rfl

theorem inv₀ (u : Floor c 0) : Floor c⁻¹ 0 := by
  obtain ⟨t,h,rfl⟩ := u
  exact ⟨_,inv_nonneg.mpr h,(Complex.ofReal_inv _).symm⟩

theorem sum₀ {ι : Type*} {f : ι → ℂ} {s : Finset ι}
    (u : ∀ i ∈ s, Floor (f i) 0) : Floor (∑ i ∈ s, f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert i s h ih =>
    rw [sum_insert h]
    simpa using (u i (mem_insert_self ..)).add (ih (fun j hj => u j (mem_insert_of_mem hj)))

lemma norm (u : Floor c a) (ha : 0 ≤ a) : c = (‖c‖:ℂ) ∧ a ≤ ‖c‖ := by
  obtain ⟨t,h,rfl⟩ := u
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.trans h)]
  exact ⟨rfl,h⟩

theorem sq (z : ℂ) : Floor (z * conj z) 0 := by
  exact ⟨_,sq_nonneg ‖z‖,by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]⟩

theorem lap (a : ℝ) : Floor (t a) 0 := by
  rw [Datum.flip,show u (-(a:ℂ)) = conj (u a) by simp [u,← Complex.exp_conj]]
  simpa using sq (u a - 1)

end Floor
end
end YMCS.Torus.Schur.Window
