import MixedDensity
/-!
Finite-order analogue of the total-action clause in A–S HasRegularCellShares.
The constants are for the normalized YMCS action, not a choice of site densities.
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

variable {p : ℕ} {r δ K s : ℝ} {l : ℕ+}

def Decay (p : ℕ) (δ K β : ℝ) (F : Field N → ℝ) : Prop :=
  ∀ b : ListOf N p, |derivative β F b| ≤ K * Real.exp (-δ * diameter b)

def Across (l : ℕ+) (τ : ℝ) (p : ℕ) : Prop :=
  ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
    ∀ {m : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
    Inputs.Stage l τ m (fine l M) β C F → Decay p δ K β F

def volume (s : ℝ) := 3 * RootCount.price 3 s 0

def point (x : Site N) (s : ℝ) (a : AngleSlot N) :=
  Real.exp (-s * dist (locate x) (fineMark N a))

lemma volume_nonneg (hs : 0 < s) : 0 ≤ volume s := by
  have z : 0 < 1 - Real.exp (-s/3) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold volume RootCount.price; positivity

lemma single (hs : 0 < s) (x : Site N) :
    ∑ a, point x s a ≤ volume s := by
  have b := VacuumDensity.count (γ := 2*s) (by positivity) x
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at b
  rw [Fintype.sum_prod_type,sum_comm]
  refine le_trans (sum_le_sum fun _ _ => b) ?_
  simp [volume,Axis]

lemma shell (hs : 0 < s) (x : Site N) (p : ℕ) :
    ∑ b : ListOf N p, (∏ i, point x s (b i)) ≤ (volume s)^p := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin p => AngleSlot N) (fun _ a => point x s a)]
  rw [prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) (single hs x) _

lemma spread (hs : 0 < s) (x : Site N) (i k : Axis) (b : ListOf N p) :
    Real.exp (-(3*s*p) * diameter (root x i k b)) ≤ ∏ a, point x s (b a) := by
  simp only [point,← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  let D : ℝ := diameter (root x i k b)
  have h (a : Fin p) : dist (locate x) (fineMark N (b a)) ≤ 3 * D :=
    separation (root x i k b) 0 a.succ
  calc
    _ = ∑ _ : Fin p, -s * (3*D) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; unfold D; ring
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonpos_left (h a) (by linarith)

lemma term_bound (hr : 0 ≤ r) (hs : 0 < s) (hk : 0 ≤ K) (e : 3*r + 3*s*p ≤ δ)
    (b : Decay (p+1) δ K β F) (x : Site N) (i k : Axis) (v : ListOf N p) :
    cost (w (fineMark N) hr {locate x}) (piece β F (root x i k v)) ≤
    K / ((p+1).factorial:ℝ) * ∏ a, point x s (v a) := by
  let z := root x i k v
  refine le_trans (weighted hr β F z) ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (b z) (by positivity)) (Real.exp_pos _).le) ?_
  rw [mul_div_right_comm, mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (Real.exp_le_exp.mpr ?_) (spread hs x i k v)
  have h := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) (diameter z))
  change _ ≤ -(3*s*p)*(diameter z:ℝ)
  linarith only [h]

def allowance (p : ℕ) (s K : ℝ) := 9 * (K / ((p+1).factorial:ℝ) * volume s ^ p)

theorem pays_at (hr : 0 ≤ r) (hs : 0 < s) (hk : 0 ≤ K) (e : 3*r + 3*s*p ≤ δ)
    (b : Decay (p+1) δ K β F) : pays hr (allowance p s K) (polynomial p β F) := by
  intro x
  have part (i k : Axis) :
      cost (w (fineMark N) hr {locate x}) (∑ v : ListOf N p, piece β F (root x i k v)) ≤
        K / ((p+1).factorial:ℝ) * volume s ^ p := by
    refine le_trans (sumCost _ _ _) ((sum_le_sum fun v _ => term_bound hr hs hk e b x i k v).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (shell hs x p) (by positivity)
  unfold polynomial
  refine (sumCost _ _ _).trans ((sum_le_sum fun i _ =>
    (sumCost _ _ _).trans (sum_le_sum fun k _ => part i k)).trans ?_)
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,allowance,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem convert_price (hp : 0 < p) (a : Across l τ (p+1)) : Uniform l τ (p+1) := by
  obtain ⟨δ,K,hd,hk,b⟩ := a
  let r := δ/6
  let s := δ/(6*p)
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have e : 3*r + 3*s*p ≤ δ := by
    unfold r s
    exact le_of_eq (by field_simp; ring)
  have w := volume_nonneg hs
  refine ⟨r,allowance p s K,hr,by unfold allowance; positivity,?_⟩
  intro m M β D G h
  exact ⟨_,pays_at hr.le hs hk e (b h),exact_degree (Inputs.solved h) p⟩

theorem cubic (a : Across l τ 3) : Uniform l τ 3 := convert_price (p := 2) (by decide) a

theorem quartic (a : Across l τ 4) : Uniform l τ 4 := convert_price (p := 3) (by decide) a

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
