import ProbeRecord
/-!
# A single volume check suffices for the three costs of the probe
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

def linkCost (b σ β : ℝ) := σ+1+b+12*log β

lemma cut_scale (hβ : 1 ≤ β) (hσ : 0 < σ)
    (b₁ : 6*(σ+1)*exp 8 ≤ β) (b₂ : (Fintype.card (Links M):ℝ) ≤ β) :
    2 ≤ β^4 * radius M β (σ*β) := by
  have pos : 0 < β := zero_lt_one.trans_le hβ
  have a₀ : 0 ≤ rate M β := by unfold rate; positivity
  have t₁ : σ*β+1 ≤ (σ+1)*β := by linarith
  have t₂ : rate M β + 2 ≤ 3*β^2 := by
    unfold rate
    nlinarith only [mul_le_mul_of_nonneg_left b₂ pos.le,hβ]
  rw [radius,← mul_div_assoc,le_div_iff₀ (by positivity),Real.exp_neg,
    ← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ 2*((σ+1)*β*(3*β^2))*exp 8 := by gcongr
    _ = 6*(σ+1)*exp 8*β^3 := by ring
    _ ≤ β*β^3 := mul_le_mul_of_nonneg_right b₁ (by positivity)
    _ = _ := by ring

lemma enough {c : ℝ} (p₀ : Prices c b) (hβ : 1 ≤ β) (hσ : 0 < σ)
    (b₁ : 6*(σ+1)*exp 8 ≤ β) (b₀ : 20 ≤ σ*β)
    (b₂ : (Fintype.card (Links M):ℝ) * linkCost b σ β ≤ σ*β/8) :
    Ready M β (σ*β) := by
  have pos := zero_lt_one.trans_le hβ
  have ne := Real.log_nonneg hβ
  have e : σ ≤ linkCost b σ β := by unfold linkCost; linarith only [p₀.price,ne]
  have y := (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans b₂
  have z : (Fintype.card (Links M):ℝ) ≤ β := by
    apply le_of_mul_le_mul_left _ hσ
    linarith only [y,b₀]
  refine ⟨pos,b₀,?_,cut_scale hβ hσ b₁ z,?_⟩
  · have v := (mul_le_mul_of_nonneg_left (p₀.lower (√β) (Real.one_le_sqrt.mpr hβ))
      (exp_pos (-1)).le).trans (normal_lower (sqrt_pos.mpr pos))
    rw [Real.sq_sqrt pos.le,← Real.exp_add,Real.log_sqrt pos.le] at v
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le v (Fintype.card (Links M)))
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    unfold linkCost at b₂
    linarith only [b₂,b₀,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Links M)))
      (show 0 ≤ σ+ (12-3/2)*log β by linarith only [ne,hσ])]
  rw [mass,width]
  have x := p₀.lower (β^4) (one_le_pow₀ hβ)
  rw [Real.log_pow] at x
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le x _)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  rw [show ((4:ℕ):ℝ) = 4 by norm_num]
  unfold linkCost at b₂
  linarith only [b₂,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Links M)))
    (show 0 ≤ σ+1 by linarith only [hσ])]

#print axioms enough

end Probe
end YMCS.Level.PureGuard
