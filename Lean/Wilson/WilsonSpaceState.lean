import WilsonSpaceGroup
/-!
# Continuity of the regularized Wilson vectors throughout the open half strip
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)


lemma zone_open : IsOpen zone := isOpen_Ioo.preimage Complex.continuous_re

def state (φ : Point → E) (p : ℕ) (z : ℂ) : E :=
  if h : z ∈ zone then φ (p,⟨z,h⟩) else 0

omit [InnerProductSpace ℂ E] in
lemma state_value (p : ℕ) {z : ℂ} (h : z ∈ zone) : state φ p z = φ (p,⟨z,h⟩) :=
  dif_pos h

variable {z w : ℂ} {p q : ℕ}

include u in
lemma Represents.entry (d : z ∈ zone) (h : w ∈ zone) :
    ⟪state φ p z,state φ q w⟫_ℂ = kernel W g c q p (w+conj z) := by
  rw [state_value _ d,state_value _ h,u.inner,pair]

include u in
lemma Represents.distance (d : z ∈ zone) (h : w ∈ zone) :
    dist (state φ p w) (state φ p z) =
      Real.sqrt ((kernel W g c p p (w+conj w)).re -
        2*(kernel W g c p p (z+conj w)).re + (kernel W g c p p (z+conj z)).re) := by
  rw [← u.entry h d,← u.entry h h,← u.entry d d,dist_eq_norm]
  simp only [← RCLike.re_to_complex,inner_self_eq_norm_sq]
  rw [← norm_sub_sq (𝕜:=ℂ),Real.sqrt_sq (norm_nonneg _)]

include u in
theorem Represents.continuous_state (p : ℕ) (d : z ∈ zone) :
    ContinuousAt (state φ p) z := by
  have r := (kernel_strip g c p p _ (add_zone d d)).continuousAt
  have a : Tendsto (fun w : ℂ => w + conj w) (𝓝 z) (𝓝 (z+conj z)) :=
    (continuous_id.add Complex.continuous_conj).continuousAt
  have b : Tendsto (fun w : ℂ => z + conj w) (𝓝 z) (𝓝 (z+conj z)) :=
    (continuous_const.add Complex.continuous_conj).continuousAt
  have f := Complex.continuous_re.continuousAt.tendsto.comp (r.tendsto.comp a)
  have y := Complex.continuous_re.continuousAt.tendsto.comp (r.tendsto.comp b)
  let k := (kernel W g c p p (z+conj z)).re
  have v := ((f.sub (y.const_mul 2)).add_const k).sqrt
  change Tendsto _ _ (𝓝 (Real.sqrt (k - 2*k + k))) at v
  rw [show k-2*k+k=0 by ring,Real.sqrt_zero] at v
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine v.congr' ?_
  filter_upwards [zone_open.eventually_mem d] with w h
  exact (u.distance (p:=p) d h).symm

#print axioms state_value
#print axioms Represents.entry
#print axioms Represents.distance
#print axioms Represents.continuous_state
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
