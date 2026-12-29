import AngleLimit

/-!
# The fixed rectangular torus construction for every integer level
-/
set_option autoImplicit false
namespace YMCS.Torus

/-- Arbitrary moving meshes and separated insertions with reference-volume subtraction. -/
theorem fixed_torus_limit {g₂ R : ℝ} (hg : 0 < g₂) (k : ℤ) (hR : 0 < R) :
    FixedTorusLimit g₂ k R :=
  Descent.Flux.from_germ (τ := 1) one_pos (Descent.Chart.uniform_germs one_pos) k hg hR

#print axioms fixed_torus_limit

end YMCS.Torus
