import WilsonSpaceSourceSmear
/-!
# Each spatial window is a Haar integral of one regular point vector
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)

variable (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Point → D} {g : JointPositive W} {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (z : Represents W g c ψ)

variable {n : ℕ} {a₀ c₀ : Date}


include r

theorem ext_probes {x y : E} (h : ∀ a, ⟪probes u r a,x⟫_ℂ = ⟪probes u r a,y⟫_ℂ) :
    x = y := by
  have e : (fun a => ⟪a,x⟫_ℂ) = fun a => ⟪a,y⟫_ℂ := by
    apply Continuous.ext_on (probes_total u r) (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
    intro a e
    dsimp only [id_eq]
    change a ∈ Submodule.span ℂ (Set.range (probes u r)) at e
    induction e using Submodule.span_induction with
    | mem y b => obtain ⟨q,rfl⟩ := b; exact h q
    | zero => simp
    | add _ _ _ _ c d => rw [inner_add_left,inner_add_left,c,d]
    | smul _ _ _ c => rw [inner_smul_left,inner_smul_left,c]
  exact ext_inner_left ℂ fun _ => congrFun e _

include m

theorem inverse_translation (v : Area) (x : E) :
    (translation u r m v).symm x = translation u r m (-v) x := by
  apply (translation u r m v).injective
  rw [LinearIsometryEquiv.apply_symm_apply,← group_add,add_neg_cancel,group_zero]

include w z

theorem point_identity (p : ℕ) (t : Date) (f : Window) :
    probes u r (p,f,t) =
      ∫ y, f.val y • translation u r m (-y) (retained u r w z p t) ∂areaLaw := by
  apply ext_probes u r
  rintro ⟨q,j,s⟩
  have e : Integrable (fun y => f.val y •
      translation u r m (-y) (retained u r w z p t)) areaLaw :=
    (f.val.continuous.smul ((spatial_strong u r m _).comp continuous_neg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [probe_inner,smear_identity u r m w z _ _ s t,← integral_inner e]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [inner_smul_right,← translate u r m y,LinearIsometryEquiv.inner_map_eq_flip,
    inverse_translation]

#print axioms ext_probes
#print axioms inverse_translation
#print axioms point_identity
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
