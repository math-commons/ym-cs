import SectorStripLimit

/-!
# A four-strip inequality with a free stationary coordinate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}
open SpectralPair (deviation)
variable {α β₀ δ ε : ℝ} {f₁ f₂ : ℕ → Packet}

open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right adjoint_adjoint)

variable {χ ψ : Packet → ℂ} {S : Sectors A φ R₀ m} {i j : Fin m}
variable {V₀ : Fin m → E}

theorem strip_test (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (g : Theory l A φ) (u : Represents A φ R₀) (x : E) (k : 0 < c)
    (h : ∀ i, Short c (W i)) (M : Grid m) :
    (massRead M (fixedRead A φ (ContinuousLinearMap.adjoint (R₀ x)) W))^2 ≤
      ‖x‖^2 * (d * CrossTrace.matchSum (simple M (front l W)) (simple M (back l c W))) := by
  have p : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  obtain ⟨D,t,e⟩ := FourStrip.stationary f a b v g k h M
  refine (lower_limit p g u x k h M e).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold FourStrip.Test CrossTrace.Cross at t
  linarith only [t]

theorem full_test (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (g : Theory l A φ) (u : Represents A φ R₀) (x : E)
    (W : Fin m → StateWord) (M : Grid m) :
    (massRead M (fixedRead A φ (ContinuousLinearMap.adjoint (R₀ x)) W))^2 ≤
      ‖x‖^2 * (d * CrossTrace.matchSum (simple M (projected A φ W)) (simple M (projected A φ W))) := by
  have p : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  have t := (compress M (centered_front p g W)).pairs (compress M (centered_back p g W))
  refine ge_of_tendsto ((t.const_mul (d:ℝ)).const_mul (‖x‖^2)) ?_
  filter_upwards [centered_short W,eventually_gt_atTop 0] with n h k
  have e := strip_test f a b v g u x (show 0 < 6*n by positivity) h M
  rw [held_fixed g] at e
  exact e

#print axioms strip_test
#print axioms full_test

end YMCS.Marked.InfiniteBox.Multiples
