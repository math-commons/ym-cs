import WOffsetPairing
/-! Sharp unequal-square convergence on the extracted sequence at any interior lag. -/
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

theorem moving_tests (p q : ℕ) (s t : Date)
    (h : Near (span M) atTop u ((s.val+t.val)/2))
    (l : Tendsto (fun i => chart (M i) (v i)) atTop (𝓝 z)) :
    TestsAt M (fun i => plate M b₀ k L p q i (u i) (v i))
      (fun y => smoothPart A B m H Z p q s t (z-y)) := by
  intro f
  have b : Tendsto (fun i => shifted (chart (M i) (v i)) f.window) atTop
      (𝓝 (shifted z f.window)) :=
    shifted_continuous.continuousAt.tendsto.comp (l.prodMk_nhds tendsto_const_nhds)
  have a := anchor_limit A B H Z p q s t b h
  rw [bump_identity A B m H Z] at a
  refine a.congr fun i => ?_
  rw [← half_move,halfTest]
  simp only [f.price_complex,Complex.conj_ofReal]

theorem separated_limit
    (d : Setting M b₀ k (fun i => L i p) (fun i => L i q) θ α γ)
    (gap : Separated α γ z) (s t : Date)
    (h : Near (span M) atTop u ((s.val+t.val)/2))
    (l : Tendsto (fun i => chart (M i) (v i)) atTop (𝓝 z)) :
    Tendsto (fun i => plate M b₀ k L p q i (u i) (v i) 0) atTop
      (𝓝 (smoothPart A B m H Z p q s t z)) := by
  have a := moving_tests A B m H Z p q s t h l
  have b : Continuous (fun y => smoothPart A B m H Z p q s t (z-y)) :=
    (smooth_cont A B m H Z p q s t).comp (continuous_const.sub continuous_id)
  refine (show z-0=z from sub_zero z) ▸ a.detect m b ?_
  intro j w y e
  have c : Tendsto (fun i => chart (M (j i)) (v (j i)-y i)) atTop (𝓝 z) := by
    simpa only [map_sub,sub_zero,Function.comp_apply] using (l.comp w).sub e
  have x := (d.pull w).stable (mean_date s t) (h.pull w) gap
    (v:=fun i => v (j i)) (w:=fun i => v (j i)-y i) (l.comp w) c
  refine x.congr fun i => ?_
  simp only [plate,displacement,sub_zero,sub_sub_sub_cancel_right]
  rfl

#print axioms moving_tests
#print axioms separated_limit

end YMCS.Torus.WilsonLoop.Time.Separation
