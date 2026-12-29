import TrackGram
import WeaveRepeat
/-!
# Move a fixed intertwiner through the explicit gauge projection
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν]
    {act : G → X → X} {K : X → X → ℂ}
    {φ : I → X → ℂ} {ρ : G → Mat J}
variable (q : Rotation G J ρ) (c : Continuous act.uncurry) (u : ∀ i, Continuous (φ i))

variable [DecidableEq I]
include q c u
omit [IsTopologicalGroup G]
lemma move {L : Mat J} (l : ∀ g, Commute L (ρ g)) (x : X) :
    repeatMat I L * image ν act φ ρ x = image ν act φ ρ x * L := by
  ext ⟨i,j⟩ k
  let A (g : G) := φ i (act g x) • ρ g
  have a : Continuous A :=
    ((u _).comp (c.comp (continuous_id.prodMk continuous_const))).smul
      (continuous_matrix q.smooth)
  have h : L * (∫ g, A g ∂ν) = (∫ g, A g ∂ν) * L := by
    rw [← left ν _ a,← right ν _ a]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [A,mul_smul_comm,smul_mul_assoc,(l g).eq]
  have d (r s : J) : (∫ g, A g ∂ν) r s = image ν act φ ρ x (i,r) s := by
    rw [Strip.mean_entry (intm ν a)]
    rfl
  have y := congrArg (fun M => M j k) h
  simp only [Matrix.mul_apply,d] at y
  simpa [Matrix.mul_apply,repeatMat,Fintype.sum_prod_type,ite_mul] using y

lemma move_adj {L : Mat J} (l : ∀ g, Commute L (ρ g)) (x : X) :
    (image ν act φ ρ x)ᴴ * repeatMat I L = L * (image ν act φ ρ x)ᴴ := by
  have d (g : G) : Commute Lᴴ (ρ g) := by
    have b := congrArg Matrix.conjTranspose (l g⁻¹).eq.symm
    rw [conjTranspose_mul,conjTranspose_mul,q.inverse,inv_inv] at b
    exact b
  have h := congrArg Matrix.conjTranspose (move ν q c u d x)
  rw [conjTranspose_mul,conjTranspose_mul,repeat_adj,conjTranspose_conjTranspose] at h
  exact h

#print axioms move
#print axioms move_adj

end Track
end YMCS.Torus.WilsonLoop.Time
