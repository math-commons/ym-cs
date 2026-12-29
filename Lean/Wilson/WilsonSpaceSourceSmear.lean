import WilsonSpaceSourceMesh
/-!
# Averaging the point-to-test limit recovers the two-test function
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


lemma avg_identity (p q : ℕ) (f g : Window) (i : ℕ) (t : ℤ) :
    avg (N i) (fun y => f.val y * halfTest N b k L p q (shifted y g) i t 0) 0 =
      tested N b k L p q f g i t - 1 := by
  rw [tested_expand,avg]
  apply sum_congr rfl
  intro v _
  rw [add_zero,← half_move,sample,div_mul_eq_mul_div]

include r w z

theorem anchored (p q : ℕ) (s t : Date) (f j : Window)
    (h : Near (span N) atTop x ((s.val+t.val)/2)) :
    TendstoUniformly
      (fun i y => f.val y * halfTest N b k L p q (shifted y j) i (x i) 0)
      (fun y => f.val y * ⟪probes u r (q,shifted y j,s),retained u r w z p t⟫_ℂ) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε e
  filter_upwards [Metric.tendstoUniformly_iff.mp (anchor_uniform u r w z p q s t j h) _ e]
    with i v
  intro y
  rw [dist_eq_norm,← mul_sub,norm_mul]
  have c := v y
  rw [dist_eq_norm] at c
  exact (mul_le_of_le_one_left (norm_nonneg _) ((f.val.norm_coe_le_norm y).trans f.2)).trans_lt c

include m in
theorem smear_identity (p q : ℕ) (s t : Date) (f j : Window) :
    R p q f j ((s.val+t.val)/2) - 1 =
      ∫ y, f.val y * ⟪probes u r (q,shifted y j,s),retained u r w z p t⟫_ℂ ∂areaLaw := by
  have d := mean_date s t
  have h := (u.tests p).prices.samples ((s.val+t.val)/2)
  have c : Continuous (fun y => f.val y *
      ⟪probes u r (q,shifted y j,s),retained u r w z p t⟫_ℂ) :=
    f.val.continuous.mul (((probe_cont u r q s).comp
      (shifted_continuous.comp (continuous_id.prodMk (continuous_const (y:=j))))).inner
        continuous_const)
  refine tendsto_nhds_unique ((u.limit p q f j _ d _ h).sub_const _)
    ((avg_moving m ⟨_,c⟩ (anchored u r w z p q s t f j h)).congr ?_)
  intro i
  exact avg_identity _ _ _ _ _ _

#print axioms avg_identity
#print axioms anchored
#print axioms smear_identity
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
