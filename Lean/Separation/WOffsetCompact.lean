import WOffsetSharp
/-! Uniform convergence on compact subsets of the separated region, for two independently placed loops. -/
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

theorem moving_error
    (d : Setting M b₀ k (fun i => L i p) (fun i => L i q) θ α γ)
    (gap : Separated α γ z)
    (l : Tendsto (fun i => chart (M i) (v i)) atTop (𝓝 z))
    {S T : ℕ → Date} (e : Tendsto S atTop (𝓝 s)) (h : Tendsto T atTop (𝓝 t)) :
    Tendsto (fun i =>
      dist (plate M b₀ k L p q i (slotAt (span M) (((S i).val+(T i).val)/2) i) (v i) 0)
        (smoothPart A B m H Z p q (S i) (T i) (chart _ (v i)))) atTop (𝓝 0) := by
  have f := continuous_subtype_val.continuousAt.tendsto.comp e
  have g := continuous_subtype_val.continuousAt.tendsto.comp h
  have y := (A.tests p).prices.round ((f.add g).div_const 2)
  have w := (separated_limit A B m H Z d gap s t y l).dist (moving_center A B m H Z l e h p q)
  rw [dist_self] at w
  exact w

theorem uniform_separated
    (d : Setting M b₀ k (fun i => L i p) (fun i => L i q) θ α γ)
    {K : Set (Date × Area)} (h : IsCompact K) (gap : ∀ x ∈ K, Separated α γ x.2)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t : Date, ∀ v y : Plane.Base (M i), (t,chart _ (v-y)) ∈ K →
      dist (plate M b₀ k L p q i (slotAt (span M) t.val i) v y)
        (smoothPart A B m H Z p q t t (chart _ (v-y))) ≤ ε := by
  let F := fun i (x : Date × Plane.Base (M i)) => (x.1,chart _ x.2)
  let G := fun i (x : Date × Plane.Base (M i)) =>
    dist (plate M b₀ k L p q i (slotAt (span M) x.1.val i) x.2 0)
      (smoothPart A B m H Z p q x.1 x.1 (chart _ x.2))
  have w : ∀ᶠ i in atTop, ∀ x, F i x ∈ K → G i x ≤ ε := by
    refine sample_uniform F G h ?_ ?_ e
    · rintro ⟨t,z⟩ _
      obtain ⟨x,r⟩ := m z
      exact ⟨fun i => (t,x i),tendsto_const_nhds.prodMk_nhds r⟩
    rintro ⟨t,z⟩ a x j
    have r := moving_error A B m H Z d (gap _ a) (v:=fun i => (x i).2)
      j.snd_nhds (S:=fun i => (x i).1) (T:=fun i => (x i).1) (s:=t) (t:=t) j.fst_nhds j.fst_nhds
    simpa only [add_self_div_two] using! r
  filter_upwards [w] with i r
  intro t v y a
  have z := r (t,v-y) a
  simpa only [G,plate,displacement,sub_zero] using z

#print axioms uniform_separated

end YMCS.Torus.WilsonLoop.Time.Separation
