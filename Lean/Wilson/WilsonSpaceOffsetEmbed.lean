import WilsonSpaceOffsetSmooth
/-!
# Old sharp and smeared packets embed unchanged after extraction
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
variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    {χ : Point → A} {g' : JointPositive Y} {c' : ∀ p q, ContinuousOn (Y p q) (Set.Ioo 0 1)}
    (z' : Represents Y g' c' χ)


include u w z l a' z'

theorem offset_embed :
    ∃ J : D →ₗᵢ[ℂ] A, ∀ n : ℕ, ∀ t : Date, J (packet ψ n t.val) = packet χ (n+1) t.val := by
  have v₀ : Dense (Submodule.span ℂ (Set.range (stockPacket ψ)) : Set D) := by
    rw [stock_range]
    exact dense_realStock z
  let V := fun x : ℕ × Date => packet χ (x.1+1) x.2.val
  have eq (x y : ℕ × Date) : ⟪V x,V y⟫_ℂ = ⟪stockPacket ψ x,stockPacket ψ y⟫_ℂ := by
    rw [stockPacket,stockPacket]
    exact (z'.packet_pair x.2.2 y.2.2).trans
      ((congrArg (· - 1) (offset_agree u w l a' y.1 x.1 (mean_date x.2 y.2))).trans
       (z.packet_pair x.2.2 y.2.2).symm)
  obtain ⟨J,h⟩ := Time.Mixed.embed v₀ eq
  exact ⟨J,fun n t => h (n,t)⟩

#print axioms offset_embed
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
