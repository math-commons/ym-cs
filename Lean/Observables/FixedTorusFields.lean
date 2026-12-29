import FixedTorusConstruction

/-!
# Continuum readings and compact uniformity on separated configurations
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Torus.Continuum
open Filter Topology
variable {g₂ R : ℝ} {n : ℕ} (hg : 0 < g₂) (k : ℤ) (hR : 0 < R) (p : Fin n → Label)

/-- The choice outside the positive-period domain is immaterial. -/
def thermal : Period → ℂ := (fixed_torus_limit hg k hR).2.1.choose

/-- The choice outside the separated domain is immaterial. -/
def correlation : Samples n → ℂ := ((fixed_torus_limit hg k hR).2.2 n p).choose

theorem thermal_limit :
    Returns (thermalNode (R:=R)) (partition g₂ k) sizes (thermal hg k hR) ∧
    ∀ L ∈ sizes, (thermal hg k hR L).im = 0 ∧ 0 < (thermal hg k hR L).re :=
  (fixed_torus_limit hg k hR).2.1.choose_spec

theorem correlation_limit :
    Returns (fieldNode (R:=R)) (reading g₂ k p) (separated n) (correlation hg k hR p) :=
  ((fixed_torus_limit hg k hR).2.2 n p).choose_spec

theorem correlation_unique {S : Samples n → ℂ}
    (h : Returns (fieldNode (R:=R)) (reading g₂ k p) (separated n) S) :
    Set.EqOn S (correlation hg k hR p) (separated n) :=
  Torus.unique_on _ _ _ h (correlation_limit hg k hR p)

theorem compact_uniform {K : Set (Samples n)} (c : IsCompact K) (s : K ⊆ separated n)
    {ε : ℝ} (e : 0 < ε) :
    ∃ d > 0, ∀ X ∈ K, ∀ o : Observation R n, dist (fieldNode o) ((0:ℝ),X) < d →
      dist (reading g₂ k p o) (correlation hg k hR p X) < ε :=
  nearby _ _ _ (correlation_limit hg k hR p) c s e

#print axioms thermal_limit
#print axioms correlation_limit
#print axioms correlation_unique
#print axioms compact_uniform

end YMCS.Torus.Continuum
