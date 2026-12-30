import WOffsetPhysical
/-! A single continuous response for tested and separated sharp pairs. -/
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

theorem joint_center (p q : ℕ) :
    Continuous (fun x : Date × Area => smoothPart A B m H Z p q x.1 x.1 x.2) := by
  have a := (retained_cont A B H Z p).comp (continuous_fst (Y:=Area))
  have b := (retained_cont A B H Z q).comp (continuous_fst (Y:=Area))
  unfold smoothPart
  apply b.inner
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := ((spatial_strong A B m (retained A B H Z p x.1)).comp
    (continuous_snd (X:=Date)).neg).continuousAt (x:=x)
  refine h.tendsto.congr_dist ?_
  have y (v : Area) (a b : E) : dist (translation A B m v a) (translation A B m v b) = dist a b :=
    (translation A B m v).isometry.dist_eq _ _
  simpa only [dist_self,Function.comp_apply,Pi.neg_apply,y] using!
    (tendsto_const_nhds (x:=retained A B H Z p x.1)).dist (a.continuousAt (x:=x)).tendsto

structure Response (M : ℕ → Shape) (b₀ : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (p q : ℕ) (α γ : ℝ) (C : Date × Area → ℂ) : Prop where
  joint : Continuous C
  tested : ∀ (t : Date) (u : ℕ → ℤ), Near (span M) atTop u t.val →
    ∀ z : Area, ∀ v : ∀ i, Plane.Base (M i),
    Tendsto (fun i => chart (M i) (v i)) atTop (𝓝 z) →
    TestsAt M (fun i => plate M b₀ k L p q i (u i) (v i)) (fun y => C (t,z-y))
  sharp : ∀ (t : Date) (u : ℕ → ℤ), Near (span M) atTop u t.val →
    ∀ z : Area, Separated α γ z → ∀ v y : ∀ i, Plane.Base (M i),
    Tendsto (fun i => chart (M i) (v i-y i)) atTop (𝓝 z) →
    Tendsto (fun i => plate M b₀ k L p q i (u i) (v i) (y i)) atTop (𝓝 (C (t,z)))
  uniform : ∀ K : Set (Date × Area), IsCompact K → (∀ x ∈ K, Separated α γ x.2) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t : Date, ∀ v y : Plane.Base (M i),
    (t,chart _ (v-y)) ∈ K →
    dist (plate M b₀ k L p q i (slotAt (span M) t.val i) v y) (C (t,chart _ (v-y))) ≤ ε

theorem response_kernel (d : Setting M b₀ k (fun i => L i p) (fun i => L i q) θ α γ) :
    Response M b₀ k L p q α γ (fun x => smoothPart A B m H Z p q x.1 x.1 x.2) where
  joint := joint_center A B m H Z p q
  tested t u h z v e :=
    moving_tests A B m H Z p q t t (by rwa [add_self_div_two]) e
  sharp t u h z gap v y e := by
    have l := separated_limit A B m H Z d gap t t (u:=u)
      (by rwa [add_self_div_two]) (v:=fun i => v i-y i) e
    simpa only [plate,displacement,sub_zero] using l
  uniform _ h a _ e := uniform_separated A B m H Z d h a e

#print axioms joint_center
#print axioms response_kernel

end YMCS.Torus.WilsonLoop.Time.Separation
