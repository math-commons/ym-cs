import WilsonSpaceSourceHalf
/-!
# A point-to-window correlator directly from the retained point vector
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


lemma mean_date (s t : Date) : (s.val + t.val)/2 ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨by linarith [s.2.1,t.2.1],by linarith [s.2.2,t.2.2]⟩

theorem perturb_half {M : ℝ} (f j : Window) (p q i : ℕ) (t : ℤ)
    (d : ∀ v y, ‖plate N b k L p q i t v y‖ ≤ M) :
    dist (halfTest N b k L p q f i t 0) (halfTest N b k L p q j i t 0) ≤ dist f j * M := by
  rw [dist_eq_norm,halfTest,halfTest,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (sample_lip (N i) f j) ((norm_nonneg _).trans (d 0 0))))
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  rw [← sub_mul,← map_sub,norm_mul,RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (d _ _) (norm_nonneg _)

include r z w

theorem dense_anchor (p q n : ℕ) (s t : Date)
    (j : Near (span N) atTop x ((s.val+t.val)/2)) :
    Tendsto (fun i => halfTest N b k L p q (windows n) i (x i) 0) atTop
      (𝓝 ⟪probes u r (q,windows n,s),retained u r w z p t⟫_ℂ) := by
  rw [retained_pair,probe_base,include_packet,z.packet_pair s.2 t.2]
  refine ((w (2*p) (2*Nat.pair q n+1) _ (mean_date s t) _ j).sub_const _).congr ?_
  exact fun _ => point_plate _ _ _ _ _

#print axioms mean_date
#print axioms perturb_half
#print axioms dense_anchor
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
