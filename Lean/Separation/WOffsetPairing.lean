import WOffsetDetect
import WilsonSpaceCompactSharp
import WilsonSpaceSourcePoint
/-! The limit of a moving anchor is integration against the translated retained kernel. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

variable {L : ℕ → ℕ → ℕ} {W : ℕ → ℕ → ℝ → ℂ}
    {R : Responses} (A : TorusLimit M b₀ k L θ R)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {φ : Profile.Quadrature.Reconstruction.Point → E} (B : Profile.Quadrature.Reconstruction.Represents (shelf R) A.positive A.time φ)
    (m : RefinesSpace M)
    (H : Records M b₀ k (sidesWithPoint L) (weightsWithPoint M) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Profile.Quadrature.Reconstruction.Point → D} {g : JointPositive W} {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (Z : Profile.Quadrature.Reconstruction.Represents W g c ψ)
    {p q : ℕ} {s t : Date} {z : Area}

include A B m H Z

theorem smooth_cont (p q : ℕ) (s t : Date) :
    Continuous (smoothPart A B m H Z p q s t) :=
  continuous_const.inner ((spatial_strong A B m _).comp continuous_neg)

theorem bump_identity (p q : ℕ) (s t : Date) (z : Area) (f : Bump) :
    ⟪probes A B (q,shifted z f.window,s),retained A B H Z p t⟫_ℂ =
      ∫ y, (f.fn y:ℂ)*smoothPart A B m H Z p q s t (z-y) ∂areaLaw := by
  have e : Integrable (fun y => f.window.val y •
      translation A B m (-y) (retained A B H Z q s)) areaLaw :=
    (f.window.val.continuous.smul ((spatial_strong A B m _).comp continuous_neg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← translate A B m z,LinearIsometryEquiv.inner_map_eq_flip,inverse_translation,
    point_identity A B m H Z,← inner_conj_symm,← integral_inner e,← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [inner_conj_symm,inner_smul_left,show f.window.val y = (f.fn y:ℂ) by rfl,
    Complex.conj_ofReal,LinearIsometryEquiv.inner_map_eq_flip,inverse_translation,
    ← group_add,show - -y + -z = -(z-y) by abel]
  rfl

#print axioms bump_identity
#print axioms smooth_cont

end YMCS.Torus.WilsonLoop.Time.Separation
