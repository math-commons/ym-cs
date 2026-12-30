import WSignedExpansion
/-! Exact Parseval identity for the retained part of an actual sharp square. -/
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

theorem cyclic :
    retained A B H Z p τ ∈
      (Submodule.span ℂ (Set.range (fun m => probes A B (p,window m,τ)))).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro x d
  let J : C(Area,ℂ) := ⟨fun y => ⟪x,translation A B f (-y) (retained A B H Z p τ)⟫_ℂ,
    continuous_const.inner ((spatial_strong A B f _).comp continuous_neg)⟩
  have e : J = 0 := by
    apply waves_determine
    intro m
    change (∫ y, wave m y * ⟪x,translation A B f (-y) (retained A B H Z p τ)⟫_ℂ ∂areaLaw) = 0
    rw [← pairing A B f H Z]
    exact (Submodule.mem_orthogonal' _ _).mp d _ (Submodule.subset_span (Set.mem_range_self m))
  simpa only [J,ContinuousMap.coe_mk,neg_zero,group_zero,ContinuousMap.zero_apply] using
    DFunLike.congr_fun e 0

theorem synthesis :
    HasSum (fun m => probes A B (p,window m,τ)) (retained A B H Z p τ) :=
  expansion _ _ (fun d => orthogonal A B f H Z p τ d)
    (component A B f H Z p τ) (cyclic A B f H Z p τ)

theorem parseval :
    HasSum (fun m => (curve R p m τ.val).re) (‖retained A B H Z p τ‖^2) := by
  let x := retained A B H Z p τ
  have e (m : Index) :
      ⟪probes A B (p,window m,τ),x⟫_ℂ = curve R p m τ.val := by
    rw [component A B f H Z,probe_inner,curve,show (τ.val+τ.val)/2=τ.val by ring]
  have q : Tendsto (fun S : Finset Index => ∑ m ∈ S, probes A B (p,window m,τ)) atTop (𝓝 x) :=
    synthesis A B f H Z p τ
  have r := Complex.continuous_re.continuousAt.tendsto.comp
    (q.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=x)))
  simp only [Function.comp_def,sum_inner,e,Complex.re_sum] at r
  simp only [← RCLike.re_to_complex,
    inner_self_eq_norm_sq] at r
  exact r

#print axioms synthesis
#print axioms parseval
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
