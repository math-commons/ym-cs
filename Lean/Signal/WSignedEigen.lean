import WSignedFourier
/-! Every wave probe is the corresponding character component of the retained vector. -/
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

namespace SpectralOrder
variable {M : ℕ → Shape} {b : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    {W : ℕ → ℕ → ℝ → ℂ} (A : TorusLimit M b k L θ R)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Reconstruction.Point → E} (B : Reconstruction.Represents (shelf R) A.positive A.time φ)
    [CompleteSpace E] (f : RefinesSpace M)
    (H : Records M b k (sidesWithPoint L) (weightsWithPoint M) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Reconstruction.Point → D} {g : JointPositive W}
    {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (Z : Reconstruction.Represents W g c ψ) (p : ℕ) (τ : Date)

include B f H Z

theorem eigen (m : Index) (x : Area) :
    translation A B f x (probes A B (p,window m,τ)) =
      wave m x • probes A B (p,window m,τ) := by
  rw [translate,point_identity A B f H Z,point_identity A B f H Z,← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change wave m (y+x) • _ = wave m x • wave m y • _
  rw [wave_add,mul_comm,mul_smul]

theorem orthogonal {m n : Index} (d : m ≠ n) :
    ⟪probes A B (p,window m,τ), probes A B (p,window n,τ)⟫_ℂ = 0 := by
  by_contra q
  apply d
  apply wave_inj
  ext x
  have r := (translation A B f x).inner_map_map (probes A B (p,window m,τ))
    (probes A B (p,window n,τ))
  rw [eigen A B f H Z,eigen A B f H Z,inner_smul_left,inner_smul_right,
    ← mul_assoc] at r
  have e := mul_right_cancel₀ q (r.trans (one_mul _).symm)
  rw [← Complex.inv_eq_conj (wave_norm _ _),← div_eq_inv_mul] at e
  exact ((div_eq_one_iff_eq (norm_ne_zero_iff.mp ((wave_norm _ _).trans_ne one_ne_zero))).mp e).symm

theorem pairing (m : Index) (x : E) :
    ⟪x,probes A B (p,window m,τ)⟫_ℂ =
      ∫ y, wave m y * ⟪x,translation A B f (-y) (retained A B H Z p τ)⟫_ℂ ∂areaLaw := by
  rw [point_identity A B f H Z]
  have e : Integrable (fun y => wave m y •
      translation A B f (-y) (retained A B H Z p τ)) areaLaw :=
    ((wave m).continuous.smul ((spatial_strong A B f _).comp continuous_neg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ⟪x,∫ y, wave m y • _ ∂areaLaw⟫_ℂ = _
  rw [← integral_inner e]
  simp only [inner_smul_right]

theorem cross_projection (q : ℕ) (σ : Date) (m : Index) :
    ⟪probes A B (p,window m,τ),retained A B H Z q σ⟫_ℂ =
      ⟪probes A B (p,window m,τ),probes A B (q,window m,σ)⟫_ℂ := by
  rw [pairing A B f H Z q σ]
  trans ∫ _ : Area, ⟪probes A B (p,window m,τ),retained A B H Z q σ⟫_ℂ ∂areaLaw
  · simp
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← inverse_translation,← LinearIsometryEquiv.inner_map_eq_flip,eigen A B f H Z,
    inner_smul_left,← mul_assoc,← Complex.inv_eq_conj (wave_norm _ _),
    mul_inv_cancel₀ (norm_ne_zero_iff.mp ((wave_norm _ _).trans_ne one_ne_zero)),one_mul]

theorem component (m : Index) :
    ⟪probes A B (p,window m,τ),retained A B H Z p τ⟫_ℂ =
      ⟪probes A B (p,window m,τ),probes A B (p,window m,τ)⟫_ℂ :=
  cross_projection A B f H Z p τ p τ m

#print axioms component
#print axioms orthogonal
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
