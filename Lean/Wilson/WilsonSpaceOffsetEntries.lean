import WilsonSpaceOffsetData
/-!
# Finite mixed entries at a moving point and agreement on the old labels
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

theorem offset_cross (p q i : ℕ) (t : ℤ) :
    ink N b k (offsetSites L p) (offsetWeights N v) 0 (2*q+1) i t - 1 =
      plate N b k L p q i t (v i) 0 := by
  simp [ink,stencil,offsetWeights,plate,offsetSites,weights_point,pointWeight,sides_point]

theorem offset_window (p q n i : ℕ) (t : ℤ) :
    ink N b k (offsetSites L p) (offsetWeights N v) 0 (2*Nat.pair q n+1+1) i t - 1 =
      halfTest N b k L p q (windows n) i t (v i) := by
  rw [ink,add_sub_cancel_left,stencil,sum_eq_single_of_mem (v i) (mem_univ _)]
  · simp only [halfTest,offsetWeights,if_pos,one_mul,weights_smooth,plate,
      offsetSites,sides_smooth,catalog,expand,Nat.unpair_pair]
  intro x _ h
  simp [offsetWeights,h]

include u w l a'

theorem offset_agree (q n : ℕ) (e : t ∈ Set.Ioo (0:ℝ) 1) :
    Y (q+1) (n+1) t = W q n t := by
  have h := (u.tests p).prices.samples t
  exact tendsto_nhds_unique (a' (q+1) (n+1) _ e _ (h.pull l)) ((w q n _ e _ h).comp l)

theorem offset_diagonal (e : t ∈ Set.Ioo (0:ℝ) 1) :
    Y 0 0 t = W (2*p) (2*p) t := by
  have h := (u.tests p).prices.samples t
  refine tendsto_nhds_unique (a' 0 0 _ e _ (h.pull l)) (((w (2*p) (2*p) _ e _ h).comp l).congr ?_)
  exact fun i => (offset_new (N:=N) (b:=b) (k:=k) (L:=L) (v:=v) p (d i) _).symm

#print axioms offset_cross
#print axioms offset_window
#print axioms offset_agree
#print axioms offset_diagonal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
