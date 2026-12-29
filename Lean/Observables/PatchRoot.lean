import PatchGain

/-!
# A dimension-independent inverse square root at an anchored spatial cost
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


lemma attach_at (hr : 0 ≤ r) (x : Site M) (X Y : Series (AngleSlot M)) :
    cost (siteCost r hr x) (X*Y) ≤ cost (siteCost r hr x) X * cost (siteCost r hr x) Y :=
  RowSubstitution.attach _ _ (Set.mem_singleton _) _ _

lemma root_inside (hd : cost (siteCost r hr x₀) d₀ ≤ 1/8)
    (hz : cost (siteCost r hr x₀) z₀ ≤ cost (siteCost r hr x₀) d₀) :
    cost (siteCost r hr x₀) (MeanSeries.iterate d₀ z₀) ≤ cost (siteCost r hr x₀) d₀ := by
  let w := siteCost r hr x₀
  have a : cost w (1+z₀) ≤ 1+cost w d₀ := by
    apply (addCost w ..).trans
    rw [oneCost]
    exact add_le_add (by simp [w,siteCost,RowSubstitution.w]) hz
  have s := SpatialCost.nonneg w d₀
  have b : cost w (z₀^2) ≤ cost w d₀^2 := by
    rw [sq,sq]
    exact (attach_at _ _ ..).trans (mul_le_mul hz hz (SpatialCost.nonneg ..) s)
  have c : cost w ((1+z₀)^2) ≤ (9/8)^2 := by
    rw [sq,sq]
    have e : cost w (1+z₀) ≤ 9/8 := a.trans (by change 1+cost (siteCost r hr x₀) d₀ ≤ _;linarith)
    exact (attach_at _ _ ..).trans (mul_le_mul e e (SpatialCost.nonneg ..) (by norm_num))
  rw [MeanSeries.iterate,scaleCost]
  refine (mul_le_mul_of_nonneg_left ((addCost w ..).trans
    (add_le_add b ((attach_at hr x₀ ..).trans
      (mul_le_mul_of_nonneg_left c s)))) (abs_nonneg _)).trans ?_
  change cost w d₀ ≤ _ at hd
  change _ ≤ cost w d₀
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left hd s]

theorem root_price (hd : cost (siteCost r hr x₀) d₀ ≤ 1/8) :
    ∃ z : Series (AngleSlot M), cost (siteCost r hr x₀) z ≤ cost (siteCost r hr x₀) d₀ ∧
      (1+d₀)*(1+z)^2 = 1 := by
  let w := siteCost r hr x₀
  let S := Metric.closedBall (0 : Series (AngleSlot M)) ‖d₀‖
  have h := (boundNorm w d₀).trans hd
  have mem {x : Series (AngleSlot M)} : x ∈ S ↔ ‖x‖ ≤ ‖d₀‖ := by simp [S,Metric.mem_closedBall]
  have hm : Set.MapsTo (MeanSeries.iterate d₀) S S := fun _ hx => mem.mpr (inside h (mem.mp hx))
  have cp : ContractingWith (1/2:ℝ≥0) (hm.restrict _ S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact MeanSeries.lip h ((mem.mp x.property).trans h) ((mem.mp y.property).trans h)
  obtain ⟨z,_,he,t⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hm cp (mem.mpr (by rw [norm_zero]; exact norm_nonneg _)) (edist_ne_top _ _)
  refine ⟨z,SpatialCost.pass w t.1 ?_,?_⟩
  · intro i
    induction i with
    | zero => simpa [zeroCost] using SpatialCost.nonneg w d₀
    | succ i ih => rw [Function.iterate_succ_apply'];exact root_inside hd ih
  have ht := congrArg (fun x => (2:ℝ) • x) (show MeanSeries.iterate d₀ z = z from he)
  simp only [MeanSeries.iterate,smul_smul] at ht
  rw [show (2:ℝ) * (-1/2) = -1 by norm_num,neg_one_smul,two_smul] at ht
  linear_combination -ht

#print axioms attach_at
#print axioms root_inside
#print axioms root_price

end YMCS.Marked.XJ.Match.Compatible.LocalLift
