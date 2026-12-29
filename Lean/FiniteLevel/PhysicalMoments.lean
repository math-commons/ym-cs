import PhysicalNormalized
/-!
# All signed centered moments of the intensive energy vanish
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
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

lemma choice (e : 0 < δ) (o : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ d.factorial * 2 / t^d < δ := by
  let t := (d.factorial:ℝ)*2/δ + 1
  have y : 1 ≤ t := le_add_of_nonneg_left (by positivity)
  have p := zero_lt_one.trans_le y
  refine ⟨t,p,(div_lt_iff₀ (pow_pos p _)).mpr ?_⟩
  have f : t ≤ t^d := by simpa using pow_le_pow_right₀ y o
  have g : (d.factorial:ℝ)*2/δ < t := lt_add_one _
  rw [div_lt_iff₀ e] at g
  exact g.trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left f e.le)

theorem Family.powers (q : Family lmt W b L) (k : ℤ) (o : 0 < d) :
    Tendsto (fun i => expectation (N:=W i) (b i) k (fun U => source k (b i) U ^ d))
      lmt (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨t,p,g⟩ := choice e o
  filter_upwards [q.transform k t one_pos] with i u
  rw [dist_zero_right,← raw_deriv k _ (source_cont _ _ _) d]
  refine lt_of_le_of_lt (cauchy p d
    (fun z _ => entire_at k _ (source_cont _ _ _) z) ?_) g
  intro z h
  have y := (norm_sub_norm_le _ _).trans_lt (u z h)
  rw [norm_one] at y
  linarith only [y]

theorem Family.zeros (q : Family lmt W b L) (k : ℤ) (t : ℝ) :
    ∀ᶠ i in lmt, ∀ s : ℂ, ‖s-b i‖ ≤ t * (b i / V (W i)) → complexZ (W i) s k ≠ 0 :=
  (q.regime k).zero_free t

#print axioms choice
#print axioms Family.powers
#print axioms Family.zeros

end Physical

end YMCS.Marked.FiniteLevel.Flow
