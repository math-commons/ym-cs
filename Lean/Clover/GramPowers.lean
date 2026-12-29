import GramOperator
/-!
# Uniform geometric decay for powers of the Wilson Gram residual
-/
set_option autoImplicit false
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Gram
noncomputable section
variable {N : Shape}
open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ} {p : J → Point N 1} {hr : 0 ≤ r}


structure Allowed (r ρ C q : ℝ) : Prop where
  pos : 0 < r
  rad : 0 < ρ
  cap : ρ ≤ 1/4
  constant : 0 ≤ C
  decay : 0 ≤ q
  lt : q < 1
  powers : ∀ {N : Shape} {J : Type} {p : J → Point N 1} {T : Input N J},
    Fits p pos.le T 1 →
    ∀ n : ℕ, Rows (actual site p pos.le) (residual ρ T ^ n) (C*q^n)

theorem exists_disk : ∃ r ρ C q : ℝ, Allowed r ρ C q := by
  obtain ⟨k,hk⟩ := choosePower (θ := 1-(1/5:ℝ)^2/2) (q := 99/100)
    budget_pos (by norm_num) (by norm_num)
  let r : ℝ := ((k+1:ℝ)*2)⁻¹
  have hp : 0 < r := by unfold r; positivity
  have sm : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have e : (k+1:ℝ)*(2*r) = 1 := by rw [← mul_assoc]; exact mul_inv_cancel₀ (by positivity)
  let C := price 4 r 0
  have cp : 0 < C := price_pos hp
  have near : Tendsto (fun y => 99/100 + C * fee r y) (𝓝[>] (0:ℝ)) (𝓝 (99/100)) := by
    have z : Continuous (fun y => 99/100 + C * fee r y) := by
      unfold fee WilsonFree.initial
      fun_prop
    simpa only [fee,WilsonFree.initial,mul_zero,zero_mul,add_zero] using
      (z.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have h₁ : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
  have h₂ : ∀ᶠ y in 𝓝[>] (0:ℝ), y ≤ 1/4 :=
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ,lt,a,b⟩ := ((near.eventually (gt_mem_nhds
    (by norm_num : (99:ℝ)/100 < 1))).and (h₁.and h₂)).exists
  have f := positive (r:=r) a.le
  refine ⟨r,ρ,C,99/100 + C*fee r ρ,hp,a,b,cp.le,by positivity,lt,?_⟩
  intro N J p T ht n
  have op := SpectralGap.dirac _ (by norm_num : (0:ℝ) ≤ 1/5)
    (by norm_num) (bounded N) lower
  have g := SpectralRows.entire site p hp.le _ budget_pos.le op
    (by norm_num : (0:ℝ) ≤ 99/100) hk (by rw [e]; exact normal_row) (site_shell hp)
  exact PowerRows.decay cp.le (by norm_num) f g (cost_change sm a.le b ht) n

#print axioms exists_disk

end
end YMCS.Torus.WilsonFree.Gram
