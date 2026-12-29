import WilsonSpaceSplitGraph
/-!
# Adjoining one arbitrary moving anchor to the selected family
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

def offsetSites (L : ℕ → ℕ → ℕ) (p i : ℕ) : ℕ → ℕ
  | 0 => L i p
  | n+1 => sidesWithPoint L i n

def offsetWeights (N : ℕ → Shape) (v : ∀ i, Plane.Base (N i))
    (i : ℕ) : ℕ → Plane.Base (N i) → ℂ
  | 0 => fun y => if y = v i then 1 else 0
  | n+1 => weightsWithPoint N i n

theorem offset_palette (d : Aperture N b k L θ) (p : ℕ) (v : ∀ i, Plane.Base (N i)) :
    Palette N b k (offsetSites L p) (offsetWeights N v) θ := by
  constructor
  · rintro (_|n)
    · exact d p
    exact d.with_point.origin n
  rintro (_|n)
  · refine Eventually.of_forall fun i => ?_
    rw [sum_eq_single_of_mem (v i) (mem_univ _)]
    · simp [offsetWeights]
    intro y _ j
    simp [offsetWeights,j]
  exact d.with_point.prices n

theorem offset_old (p l n i : ℕ) (t : ℤ) :
    ink N b k (offsetSites L p) (offsetWeights N v) (l+1) (n+1) i t =
    ink N b k (sidesWithPoint L) (weightsWithPoint N) l n i t := rfl

theorem offset_new (p i : ℕ) (t : ℤ) :
    ink N b k (offsetSites L p) (offsetWeights N v) 0 0 i t =
    ink N b k (sidesWithPoint L) (weightsWithPoint N) (2*p) (2*p) i t := by
  simp [ink,stencil,offsetWeights,pointWeight,weights_point,plate,offsetSites,
    sides_point,displacement]

#print axioms offset_palette
#print axioms offset_old
#print axioms offset_new
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
