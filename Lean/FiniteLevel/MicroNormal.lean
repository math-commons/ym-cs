import MicroPeel
/-!
# Normal convergence in varying disks from a vanishing reading at each small radius
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb
namespace Micro
variable {z : ℂ} {f : ℂ → ℂ} {R t : ℝ}
variable {I : Type} {lmt : Filter I} {F : I → ℂ → ℂ} {A : I → ℝ}

structure Vanishing (lmt : Filter I) (F : I → ℂ → ℂ) (A : I → ℝ) : Prop where
  regular : ∀ᶠ i in lmt, Disk (F i) (A i)
  sample : ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ i in lmt, ∃ z : ℂ, ‖z‖ = t ∧ ‖F i ((A i:ℂ)*z)‖ < δ

lemma head_limit (m : ℕ)
    (u : ∀ d < m, Tendsto (fun i => coef (F i) (A i) d) lmt (𝓝 0)) :
    Tendsto (fun i => headCost (F i) (A i) m) lmt (𝓝 0) := by
  have b (d : ℕ) (p : d ∈ range m) :
      Tendsto (fun i => ‖coef (F i) (A i) d‖) lmt (𝓝 0) := by
    simpa only [norm_zero] using (u d (mem_range.mp p)).norm
  simpa only [headCost,sum_const_zero] using tendsto_finsetSum (range m) b

theorem Vanishing.limit (v : Vanishing lmt F A) (m : ℕ) :
    Tendsto (fun i => coef (F i) (A i) m) lmt (𝓝 0) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    refine Metric.tendsto_nhds.mpr fun δ d => ?_
    let t := min (δ/8) (1/2)
    have a : 0 < t := lt_min (by positivity) (by norm_num)
    have b : t ≤ 1/2 := min_le_right _ _
    let ε := δ * t^m / 4
    have u : 0 < ε := by unfold ε; positivity
    have y := mul_le_mul_of_nonneg_right (show t ≤ δ/8 from min_le_left _ _)
      (pow_nonneg a.le m)
    filter_upwards [v.regular,v.sample t a b ε u,
      (head_limit m ih).eventually_lt_const u] with i r p e
    obtain ⟨z,g,s⟩ := p
    rw [dist_zero_right]
    apply lt_of_mul_lt_mul_right _ (pow_nonneg a.le m)
    unfold ε at s e
    linarith only [r.coefficient g b m,s,e,y]

theorem Vanishing.head (v : Vanishing lmt F A) (m : ℕ) :
    Tendsto (fun i => headCost (F i) (A i) m) lmt (𝓝 0) :=
  head_limit m (fun i _ => v.limit i)

#print axioms head_limit
#print axioms Vanishing.limit
#print axioms Vanishing.head

end Micro

end YMCS.Marked.FiniteLevel.Flow
