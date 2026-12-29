import WilsonSpaceSourceAnchor
/-!
# Even a sharp spatial insertion can be moved against a continuous test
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


include r z w

theorem anchor_limit (p q : ℕ) (s t : Date) {f : Window} {v : ℕ → Window}
    (d : Tendsto v atTop (𝓝 f)) (j : Near (span N) atTop x ((s.val+t.val)/2)) :
    Tendsto (fun i => halfTest N b k L p q (v i) i (x i) 0) atTop
      (𝓝 ⟪probes u r (q,f,s),retained u r w z p t⟫_ℂ) := by
  let C (h : Window) := ⟪probes u r (q,h,s),retained u r w z p t⟫_ℂ
  let M := modulus θ (pad ((s.val+t.val)/2)) + 1
  obtain ⟨n,h⟩ := approximate f
  have a : Tendsto (fun i => C (windows (n i))) atTop (𝓝 (C f)) :=
    (((probe_cont u r q s).continuousAt.tendsto.comp h).inner (𝕜:=ℂ) tendsto_const_nhds)
  have b₀ := ((tendsto_const_nhds (x:=f)).dist h).mul_const M
  have e := b₀.add (tendsto_iff_dist_tendsto_zero.mp a)
  rw [dist_self,zero_mul,zero_add] at e
  apply Metric.tendsto_nhds.mpr
  intro ε l
  obtain ⟨m,d₀⟩ := (e.eventually (gt_mem_nhds l)).exists
  have y := dense_anchor u r w z p q (n m) s t j
  have c := ((d.dist (tendsto_const_nhds (x:=windows (n m)))).mul_const M).add
    (y.dist (tendsto_const_nhds (x:=C f)))
  filter_upwards [u.tests.amount p q j (mean_date s t),c.eventually (gt_mem_nhds d₀)]
    with i g₀ g₁
  exact (dist_triangle _ _ _).trans_lt ((add_le_add (perturb_half (v i) (windows (n m))
    p q i (x i) g₀) le_rfl).trans_lt g₁)

#print axioms anchor_limit
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
