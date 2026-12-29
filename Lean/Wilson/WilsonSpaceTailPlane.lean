import WilsonSpaceTailView
/-!
# The physical point and the mixed spatial averages use one field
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


def anchorField (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (p : ℕ) (x : ℕ → ℤ) :=
  planeKernel N b k (fun i => L i p) x

theorem anchor_plane (p i : ℕ) (v y : Plane.Base (N i)) :
    plate N b k L p p i (x i) v y = anchorField N b k L p x i (v-y) := by
  rw [plate,displacement]
  rfl

theorem anchor_origin (p i : ℕ) :
    ink N b k (sidesWithPoint L) (weightsWithPoint N) (2*p) (2*p) i (x i) - 1 =
      anchorField N b k L p x i 0 := by
  rw [ink,add_sub_cancel_left,stencil,weights_point,sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp only [pointWeight,if_pos,one_mul,map_one,sides_point,anchor_plane,sub_zero,anchorField]
    intro y _ d
    simp [pointWeight,d]
  intro y _ d
  simp [pointWeight,d]

theorem anchor_error (p i : ℕ) (f : Bump) (v : Plane.Base (N i)) :
    f.error (anchorField N b k L p x i) v =
      f.total (N i) * (anchorField N b k L p x i 0).re -
      (halfTest N b k L p p f.window i (x i) v).re := by
  rw [f.error_eq,halfTest]
  simp_rw [anchor_plane]

#print axioms anchor_plane
#print axioms anchor_origin
#print axioms anchor_error
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
