import DoubleHessian
set_option autoImplicit false
open Filter Finset
open scoped Topology
namespace YMCS.HighForm
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {A : E →ₗ[ℝ] E} {B : F →ₗ[ℝ] F} {f : E → ℝ} {g : F → ℝ}

variable {L : E →ₗ[ℝ] F} {S : F →ₗ[ℝ] F}


/-- Match the restriction of the Hessian once its image is known to
lie in the invariant subspace. -/
theorem invariant_hessian {d : ℝ}
    (eq : ∀ᶠ x in 𝓝 0, g (L x) = d*f x)
    (hom : ∀ x y, inner ℝ (L x) (L y) = d*inner ℝ x y)
    (desc : ∀ x, ∃ y, B (L x) = L y)
    (h : A.IsSymmetric) (w : B.IsSymmetric)
    (j : Second f A) (k : Second g B) (x : E) : B (L x) = L (A x) := by
  have t := restricted j k d eq
  obtain ⟨y,e⟩ := desc x
  have u (z : E) : inner ℝ (B (L x)) (L z) = inner ℝ (L (A x)) (L z) := by
    have q := t (x+z)
    rw [map_add,expand w,expand h,t x,t z] at q
    rw [hom]
    linarith only [q]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  have r := u (y-A x)
  rw [map_sub,← e] at r
  rw [inner_sub_left,r,sub_self]

theorem transport_second (A' : F →ₗ[ℝ] F) {f' : F → ℝ} (p : Function.Surjective S)
    (h : ∀ x y, inner ℝ (S x) (S y) = inner ℝ x y)
    (r : ∀ᶠ y in 𝓝 0, g (S y) = f' y)
    (h' : A'.IsSymmetric) (w : B.IsSymmetric) (j : Second f' A') (k : Second g B) (x : F) :
    B (S x) = S (A' x) := by
  have m := restricted j k 1 (L := S) (by simpa using r)
  have t (v : F) : inner ℝ (B (S x)) v = inner ℝ (S (A' x)) v := by
    obtain ⟨y,rfl⟩ := p v
    rw [h]
    have u := m (x+y)
    rw [map_add,expand w,expand h',m x,m y] at u
    linarith only [u]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [inner_sub_left,t,sub_self]

theorem commutation (p : Function.Surjective S)
    (h : ∀ x y, inner ℝ (S x) (S y) = inner ℝ x y)
    (r : ∀ᶠ y in 𝓝 0, g (S y) = g y)
    (w : B.IsSymmetric) (k : Second g B) (x : F) :
    B (S x) = S (B x) :=
  transport_second B p h r w w k k x

end
end YMCS.HighForm
