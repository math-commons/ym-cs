import ReplicaInside
/-!
# A polynomial degree makes both clip estimates affordable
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

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

def degree (β : ℝ) := ⌈β^10⌉₊

lemma sandwich (hβ : 2 ≤ β) :
    β^10 ≤ (degree β:ℝ) ∧ (degree β:ℝ) ≤ β^11 := by
  have a : 1 ≤ β := by linarith only [hβ]
  have u := one_le_pow₀ a (n:=10)
  refine ⟨Nat.le_ceil _,?_⟩
  have p := (Nat.ceil_lt_add_one (zero_le_one.trans u)).le
  rw [show β^11 = β^10*β by ring]
  unfold degree
  linarith only [u,p,mul_le_mul_of_nonneg_left hβ (zero_le_one.trans u)]

lemma suppress (hβ : 2 ≤ β) (hs : 16*σ ≤ β) :
    8*(σ*β) ≤ (degree β:ℝ)*width β/2 := by
  have p : 0 < β := by linarith only [hβ]
  have y : 0 < width β := by unfold width; positivity
  have v : β^10*width β/2 = β^2/2 := by
    unfold width
    field_simp
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sandwich hβ).1 y.le) (by norm_num : (0:ℝ)≤2))
  rw [v]
  linarith only [mul_le_mul_of_nonneg_right hs p.le]

theorem reserve {c : ℝ} (p₀ : Prices c b) (hβ : 2 ≤ β) (hσ : 0 < σ)
    (budget : (Fintype.card (Links M):ℝ) * linkCost b σ β ≤ σ*β/32) :
    exp (-(σ*β/8)) ≤ (clipped M (width β) (degree β)).real Set.univ := by
  have a : 1 ≤ β := by linarith only [hβ]
  have u : β^4 ≤ (degree β:ℝ) :=
    (pow_le_pow_right₀ a (by decide : 4 ≤ 10)).trans (sandwich hβ).1
  have t := (one_le_pow₀ a).trans u
  refine le_trans ?_ (lower M t (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (by have := zero_lt_one.trans_le a; positivity) u) _))
  have hp : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  have x := mul_le_mul hp (p₀.lower _ t) (exp_pos _).le (by norm_num)
  rw [← Real.exp_add] at x
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le x _)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have z := Real.log_le_log (zero_lt_one.trans_le t) (sandwich hβ).2
  rw [Real.log_pow,show ((11:ℕ):ℝ)=11 by norm_num] at z
  have r₁ : -(4*linkCost b σ β) ≤ -1+(-b-3*log (degree β:ℝ)) := by
    unfold linkCost
    linarith only [z,Real.log_nonneg a,p₀.price,hσ]
  linarith only [budget,mul_le_mul_of_nonneg_left r₁ (Nat.cast_nonneg (α:=ℝ)
    (Fintype.card (Links M)))]

#print axioms suppress
#print axioms reserve

end Replica

end Probe
end YMCS.Level.PureGuard

