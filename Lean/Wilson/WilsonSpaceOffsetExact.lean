import WilsonSpaceOffsetBound
/-!
# Uncut centered sharp pairs with freely rounded space and time arguments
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

include r m w z j

theorem offset_excess (p q : ℕ) (s t : Date) (h : Near (span N) atTop x ((s.val+t.val)/2)) :
    Tendsto (fun i => max 0 (dist (plate N b k L p q i (x i) (v i) 0)
      (smoothPart u r m w z p q s t a₁) - missing u r w z p q s t)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro f d
  obtain ⟨l,Y,c₀,g₀⟩ := ((offset_palette u.tests p v).pull d).records
  have j₀ := d.comp c₀.tendsto_atTop
  have e := offset_bound u r m w z j j₀ g₀ q s t
  have a : Tendsto (fun i => plate N b k L p q (f (l i)) (x (f (l i))) (v (f (l i))) 0)
      atTop (𝓝 (Y 0 (2*q+1) ((s.val+t.val)/2) - 1)) := by
    refine ((g₀ 0 (2*q+1) _ (mean_date s t) _ (h.pull j₀)).sub_const 1).congr ?_
    exact fun i => offset_cross _ _ _ _
  have u₀ := (tendsto_const_nhds (x:=(0:ℝ))).max
    ((a.dist (tendsto_const_nhds (x:=smoothPart u r m w z p q s t a₁))).sub_const
      (missing u r w z p q s t))
  rw [max_eq_left (sub_nonpos.mpr e)] at u₀
  exact ⟨l,u₀⟩

theorem offset_exact (p q : ℕ) (s t : Date) (h : Near (span N) atTop x ((s.val+t.val)/2))
    (e : residual u r w z p t = 0 ∨ residual u r w z q s = 0) :
    Tendsto (fun i => plate N b k L p q i (x i) (v i) 0) atTop
      (𝓝 (smoothPart u r m w z p q s t a₁)) := by
  have g := offset_excess u r m w z j p q s t h
  have a : missing u r w z p q s t = 0 := by
    rcases e with h|h <;> simp [missing,h]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [a,sub_zero,max_eq_right dist_nonneg] using g

#print axioms offset_excess
#print axioms offset_exact
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
