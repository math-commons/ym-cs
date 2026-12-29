import WilsonSpaceOffsetEmbed
import WilsonSpaceOffsetCauchy
/-!
# Regular components of both offset vectors are forced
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

variable {v : ∀ i, Plane.Base (N i)} {a₁ : Area}
    (j : Tendsto (fun i => chart _ (v i)) atTop (𝓝 a₁))
variable {d : ℕ → ℕ} (l : Tendsto d atTop atTop) {Y : ℕ → ℕ → ℝ → ℂ}
    (a' : Records (N ∘ d) (b ∘ d) k (offsetSites L p ∘ d)
      (fun i => offsetWeights N v (d i)) Y)
variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] 
    {χ : Point → A} {g' : JointPositive Y} {c' : ∀ p q, ContinuousOn (Y p q) (Set.Ioo 0 1)}
    (z' : Represents Y g' c' χ)

variable {J : D →ₗᵢ[ℂ] A} (ij : ∀ n : ℕ, ∀ t : Date, J (packet ψ n t.val) = packet χ (n+1) t.val)


include r w z ij

theorem offset_fixed (q : ℕ) (s : Date) :
    Shadow (J.comp (includeStock u r w z)) (packet χ (2*q+1) s.val)
      (retained u r w z q s) ‖residual u r w z q s‖ := by
  refine ⟨?_,norm_nonneg _,?_⟩
  · intro y
    change ⟪J (includeStock u r w z y),_⟫_ℂ = _
    rw [← ij,LinearIsometry.inner_map_map,retained_pair]
  rw [← ij,LinearIsometry.norm_map,budget_split,z.packet_square s.2]

include m l a' z' j

theorem offset_moving (t : Date) :
    Shadow (J.comp (includeStock u r w z)) (packet χ 0 t.val)
      (translation u r m (-a₁) (retained u r w z p t)) ‖residual u r w z p t‖ := by
  let K := J.comp (includeStock u r w z)
  let y := translation u r m (-a₁) (retained u r w z p t)
  refine ⟨?_,norm_nonneg _,?_⟩
  · have e : (fun x => ⟪K x,packet χ 0 t.val⟫_ℂ) = fun x => ⟪x,y⟫_ℂ := by
      apply Continuous.ext_on (dense_realStock r) (K.continuous.inner continuous_const)
        (continuous_id.inner continuous_const)
      intro x h
      dsimp only [id_eq]
      change x ∈ Submodule.span ℂ (realStock φ) at h
      induction h using Submodule.span_induction with
      | mem x g =>
        obtain ⟨n,s,rfl⟩ := g
        dsimp only [K,y]
        change ⟪J (includeStock u r w z (packet φ n s.val)),_⟫_ℂ = _
        rw [include_packet,ij,z'.packet_pair s.2 t.2,
          offset_stock u r m w z j l a' n s t]
      | zero => simp
      | add _ _ _ _ h k => rw [map_add,inner_add_left,inner_add_left,h,k]
      | smul _ _ _ h => rw [map_smul,inner_smul_left,inner_smul_left,h]
    exact fun x => congrFun e x
  rw [LinearIsometryEquiv.norm_map,budget_split,z'.packet_square t.2,
    offset_diagonal u w l a' t.2]

#print axioms offset_fixed
#print axioms offset_moving
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
