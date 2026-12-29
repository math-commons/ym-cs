import WilsonSpaceSourcePacked
/-!
# The sharp and spatially averaged data agree on the common dense stock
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

variable (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)


def oddPair (W : ℕ → ℕ → ℝ → ℂ) (p q : ℕ) := W (2*p+1) (2*q+1)

include w

theorem smooth_basis (d : Aperture N b k L θ) : BasisData N b k L θ (oddPair W) := by
  refine ⟨d,?_⟩
  intro p q t z x h
  refine (w (2*p+1) (2*q+1) _ z _ h).congr ?_
  intro i
  unfold ink plate
  simp only [weights_smooth,sides_smooth]

include u in
theorem alignment (p q : ℕ) (e : t ∈ Set.Ioo (0:ℝ) 1) :
    W (2*p+1) (2*q+1) t = shelf R p q t := by
  have h := (smooth_basis w u.tests).recorded
  obtain ⟨_,d⟩ := u.restrict (fun i => (Nat.unpair i).1) (fun i => windows (Nat.unpair i).2)
  have n := (u.tests p).prices.samples t
  exact tendsto_nhds_unique (h p q t e _ n) (d p q t e _ n)

omit w in
theorem joint_choice (d : Aperture N b k L θ) :
    ∃ (f : ℕ → ℕ) (R : Responses) (W : ℕ → ℕ → ℝ → ℂ), StrictMono f ∧
      TorusLimit (N ∘ f) (b ∘ f) k (L ∘ f) θ R ∧ Records (N ∘ f) (b ∘ f) k
        (sidesWithPoint (L ∘ f)) (weightsWithPoint (N ∘ f)) W := by
  obtain ⟨f,W,v,e⟩ := d.with_point.records
  have z : Aperture (N ∘ f) (b ∘ f) k (L ∘ f) θ := fun p => (d p).pull v.tendsto_atTop
  have y : Records (N ∘ f) (b ∘ f) k
      (sidesWithPoint (L ∘ f)) (weightsWithPoint (N ∘ f)) W := e
  obtain ⟨R,u⟩ := (smooth_basis y z).extend
  exact ⟨f,R,W,v,u,y⟩

#print axioms smooth_basis
#print axioms alignment
#print axioms joint_choice
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
