import CloverContinuum
import FixedTorusFields

/-! Reflection positivity of the constructed correlations on fixed rectangular tori. -/
set_option autoImplicit false
namespace YMCS.Torus.Continuum

/-- The continuum clover correlations give a positive semidefinite form on
separated products in the open positive half-period at every integer level. -/
theorem correlation_os {g₂ R : ℝ} (hg : 0 < g₂) (k : ℤ) (hR : 0 < R) :
    YMCS.Marked.LinkRP.OS (fun _ p => correlation hg k hR p) :=
  YMCS.Marked.LinkRP.separated_os hg hR (fun _ p => correlation_limit hg k hR p)

#print axioms correlation_os

end YMCS.Torus.Continuum
