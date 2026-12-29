import LinkBallMass
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

/-- The constants for one half and one cube, using a common bound
on the cube site count. K bounds twice the half log center minus the
cube log center, including all scalars. -/
def heatPrice (H C D K B : ℝ) :=
  K + 2*log 2 + slope C 0 D * H + 15/2 * log B

theorem heat_comparison {f f' z' : ℝ}
    (a : CenterRange M B C D z f) (b : CenterRange M' B C D z' f')
    (p : 0 ≤ C) (q : 0 ≤ D) (u : 0 < B)
    (size : count M = 2*count M') (lim : count M ≤ H)
    (center : 2*log f'-log f ≤ K) :
    2*log z'-log z ≤ heatPrice H C D K B := by
  have h := mul_le_mul_of_nonneg_left lim (by unfold slope; positivity : 0 ≤ slope C 0 D)
  have sn : log (√B) = log B/2 := by rw [log_sqrt u.le]
  have e : (Fintype.card (Node M'):ℝ) = count M' - 1 := by linarith only [count_node M']
  obtain ⟨low,_⟩ := a
  obtain ⟨_,up⟩ := b
  rw [roofLog,e,sn] at up
  rw [floorLog,size,sn] at low
  rw [size] at h
  unfold heatPrice
  unfold slope at *
  linarith only [center,low,up,h,q]

/-- The three elementary inequalities needed at a bounded box.
The last one charges the full eighth power of the reflected event. -/
structure RoundBudget (H C D K t r γ B : ℝ) : Prop where
  scale : 1 ≤ B
  survival : H * exp (-(24*γ*B)) ≤ 1/2
  tail : H * exp (-(24*γ*B)) +
    exp (slope C 0 D * H + 9/2*log B - t*B*r) ≤ exp (-(16*γ*B))
  returnCost : 11 * heatPrice H C D K B ≤ 8*γ*B

/-- The constant part of a sufficient one-cell cost. The coefficient
of log B is chosen above 11*(15/2)/8. -/
def padding (H C D K : ℝ) :=
  let P := slope C 0 D * H
  max 0 (max (log H + log 2) (max (P+log 2) (2*(K+2*log 2+P))))

lemma round_paid (hh : 1 ≤ H) (b : 1 ≤ B) (a : 0 < γ) (m : 32*γ ≤ t*r)
    (w : padding H C D K + 11*log B ≤ γ*B) : RoundBudget H C D K t r γ B := by
  let P := slope C 0 D * H
  let Q := K + 2*log 2 + P
  have f : max 0 (max (log H + log 2) (max (P+log 2) (2*Q))) ≤ γ*B - 11*log B :=
    le_sub_iff_add_le.mpr w
  simp only [max_le_iff] at f
  obtain ⟨room,i,j,k₀⟩ := f
  have h := log_nonneg b
  have g := zero_lt_one.trans_le b
  have x := mul_pos a g
  have y := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have lower := mul_le_mul_of_nonneg_right m g.le
  have u : H * exp (-(24*γ*B)) ≤ exp (-(16*γ*B))/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),
      ← exp_log (zero_lt_one.trans_le hh),← exp_add,
      ← exp_log (show (0:ℝ) < 2 by norm_num),← exp_add,exp_le_exp]
    linarith only [i,h,x]
  refine ⟨b,u.trans (div_le_div_of_nonneg_right (exp_le_one_iff.mpr ?_) (by norm_num)),?_,?_⟩
  · linarith only [x]
  · have v : exp (P + 9/2*log B - t*B*r) ≤ exp (-(16*γ*B))/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),
        ← exp_log (show (0:ℝ) < 2 by norm_num),← exp_add,exp_le_exp]
      rw [exp_log (by norm_num : (0:ℝ) < 2)]
      linarith only [j,h,x,lower]
    unfold P at v
    linarith only [u,v]
  · unfold heatPrice
    unfold Q P at k₀
    linarith only [h,k₀,x,room]

/-- Polynomial pressure and moment costs are absorbed once, before
the depth and the rectangular target periods have been specified. -/
theorem round_eventually (H C D K : ℝ) (hh : 1 ≤ H)
    (a : 0 < γ) (m : 32*γ ≤ t*r) :
    ∀ᶠ B : ℝ in atTop, RoundBudget H C D K t r γ B := by
  filter_upwards [eventually_ge_atTop 1,log_threshold (padding H C D K) a] with B b e
  exact round_paid hh b a m (by linarith only [e,log_nonneg b])

end
end YMCS.Torus.Vacuum.Forest
