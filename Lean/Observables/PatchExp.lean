import PatchUnit

/-!
# Taylor estimates for exponentials of small matrix rows
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}

variable {a₀ : ℝ}

variable {h : 4 ≤ l.val}

open scoped NNReal YMCS.AbsoluteSeries
variable {M : Shape} {x₀ : Site M} {r : ℝ} {hr : 0 ≤ r}
variable {d₀ z₀ : Series (AngleSlot M)}


open scoped Matrix.Norms.Operator
open NormedSpace

lemma row_power {X : Two (Series (AngleSlot M))} {a : ℝ}
    (b : ∀ i j, cost (siteCost r hr x₀) (X i j) ≤ a) (n : ℕ) (i j : Color) :
    cost (siteCost r hr x₀) ((X^n) i j) ≤ (2*a)^n := by
  have e := (SpatialCost.nonneg _ _).trans (b 0 0)
  induction n generalizing i j with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply]
    split
    · simp [oneCost,siteCost,RowSubstitution.w]
    exact (zeroCost _).le.trans zero_le_one
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,Fin.sum_univ_two]
    have m (u) := (attach_at hr x₀ ((X^n) i u) (X u j)).trans
      (mul_le_mul (ih i u) (b u j) (SpatialCost.nonneg ..) (by positivity))
    exact (addCost _ ..).trans ((add_le_add (m 0) (m 1)).trans_eq (by ring))

set_option backward.isDefEq.respectTransparency false in
lemma row_tail {X : Two (Series (AngleSlot M))} {a : ℝ}
    (b : ∀ i j, cost (siteCost r hr x₀) (X i j) ≤ a) (e : a ≤ 1/4)
    (i j : Color) :
    cost (siteCost r hr x₀) ((exp X - 1 - X) i j) ≤ 8*a^2 := by
  let w := siteCost r hr x₀
  have s := (SpatialCost.nonneg _ _).trans (b 0 0)
  have h : HasSum (fun n : ℕ => (((n+2).factorial:ℝ)⁻¹) • X^(n+2)) (exp X-1-X) := by
    simpa [Nat.add_assoc] using (hasSum_nat_add_iff' 1).mpr (exp_tail X)
  have t := ((continuous_id.matrix_elem i j).tendsto _).comp h
  apply SpatialCost.pass w t
  intro F
  simp only [Function.comp_apply,id_eq,Matrix.sum_apply,Matrix.smul_apply]
  refine (sumCost w ..).trans ?_
  have z (n : ℕ) : cost w ((((n+2).factorial:ℝ)⁻¹) • (X^(n+2)) i j) ≤
      (2*a)^2 * (1/2:ℝ)^n := by
    rw [scaleCost,abs_of_nonneg (by positivity)]
    have f : (1:ℝ) ≤ (n+2).factorial := by exact_mod_cast Nat.factorial_pos _
    refine (mul_le_of_le_one_left (SpatialCost.nonneg ..) (inv_le_one_of_one_le₀ f)).trans
      ((row_power b _ _ _).trans ?_)
    rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left ((2*a)^2)
  exact (sum_le_sum (fun n _ => z n)).trans ((g.summable.sum_le_tsum F (fun _ _ => by positivity)).trans_eq
    (g.tsum_eq.trans (by ring)))

#print axioms row_power
#print axioms row_tail

end YMCS.Marked.XJ.Match.Compatible.LocalLift
