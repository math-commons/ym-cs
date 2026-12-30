import WSignedMeasured
/-! Sharp pairs at separated physical displacements for every integer level. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace IntegerLevel
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (paired mean_invariant rebased_kernel)
variable {β : ℝ} {a b : ℕ} {j : ℤ}

open SpectralOrder BandSignal
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    {W : ℕ → ℕ → ℝ → ℂ} {p : ℕ} {m : Index} {c γ r w ε : ℝ}

def orient (j : ℤ) (x : ℂ) := if 0 ≤ j then x else conj x

lemma centered_at (j : ℤ) (v : Plane.Base N) (u : ℤ) :
    reading N β j a b v u - 1 = orient j (reading N β j.natAbs a b v u - 1) := by
  unfold orient
  split
  · rename_i e
    rw [Int.natCast_natAbs,abs_of_nonneg e]
  · rename_i e
    rw [Int.natCast_natAbs,abs_of_nonpos (le_of_not_ge e),reverse_reading,
      map_sub,map_one,starRingEnd_self_apply]

lemma preserves (j : ℤ) : Isometry (orient j) := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [orient]
  split
  · rfl
  rw [dist_eq_norm,← map_sub,RCLike.norm_conj,dist_eq_norm]

structure Position (M : ℕ → Shape) (b : ℕ → ℝ) (j : ℤ) (L : ℕ → ℕ → ℕ)
    (p q : ℕ) (α γ : ℝ) (C : Date × Area → ℂ) : Prop where
  joint : Continuous C
  sharp : ∀ (t : Date) (u : ℕ → ℤ), Near (span M) atTop u t.val →
    ∀ z : Area, Separated α γ z → ∀ v : ∀ i, Plane.Base (M i),
    Tendsto (fun i => chart (M i) (v i)) atTop (𝓝 z) →
    Tendsto (fun i => reading (M i) (b i) j (L i p) (L i q) (v i) (u i) - 1)
      atTop (𝓝 (C (t,z)))
  uniform : ∀ K : Set (Date × Area), IsCompact K → (∀ x ∈ K, Separated α γ x.2) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t : Date, ∀ v : Plane.Base (M i),
    (t,chart _ v) ∈ K →
    dist (reading (M i) (b i) j (L i p) (L i q) v (slotAt (span M) t.val i) - 1)
      (C (t,chart _ v)) ≤ ε

theorem position {C : Date × Area → ℂ} {q : ℕ}
    (u : Response M b₀ j.natAbs L p q α γ C) :
    Position M b₀ j L p q α γ (orient j ∘ C) where
  joint := (preserves j).continuous.comp u.joint
  sharp t y e z a v d := by
    have l := u.sharp t y e z a v (fun _ => 0) (by simpa using d)
    simp only [plate,place_origin] at l
    simp only [centered_at j,reading_eq]
    exact ((preserves j).continuous.continuousAt.tendsto.comp l)
  uniform K a e ε b := by
    filter_upwards [u.uniform K a e ε b] with i w
    intro t v h
    rw [Function.comp_apply,centered_at,reading_eq,(preserves j).dist_eq]
    simpa only [plate,place_origin,sub_zero] using w t v 0 (by simpa using h)

#print axioms position

end IntegerLevel
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
