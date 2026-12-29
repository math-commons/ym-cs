import Rebase

namespace YMCS.RowSubstitution
open SpatialCost AbsoluteSeries Finset Metric Real
noncomputable section

variable {Y J L : Type*} [PseudoMetricSpace Y] [Finite Y] (p : J → Y)
  {r : ℝ} (hr : 0 ≤ r)

variable {X : Type*} [PseudoMetricSpace X] [Finite X] (rebase : X → Y)
    {μ γ : ℝ}

variable {α : Type*}
  (U : Set X) (s : α → Finset L) (b : α → L → X) (c : α → ℂ)
  (B : α → L → AbsoluteSeries.A (J →₀ ℕ))

theorem frozen (V : Set Y) (y : L → Y) (F G : L → AbsoluteSeries.A (J →₀ ℕ))
    (z : ℂ) (T : Finset L) (h : ∀ i ∈ T, y i ∈ V)
    {q ε : ℝ} (room : q < 1) (he : 0 ≤ ε)
    (hF : ∀ i ∈ T, F i = G i ∨ cost (w p hr {y i}) (F i) ≤ q)
    (hG : ∀ i ∈ T, cost (w p hr {y i}) (G i) ≤ 1)
    (hD : ∀ i ∈ T, cost (w p hr {y i}) (F i-G i) ≤ ε) :
    cost (w p hr V) (atom 0 z * ∏ i ∈ T, F i - atom 0 z * ∏ i ∈ T, G i) ≤
      exp (r * diam V) * ‖z‖ * (ε/(1-q)) := by
  classical
  have h1 := sub_pos.mpr room
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,sub_self,zeroCost]
    positivity
  | @insert i T hi ih =>
    have ins := subset_insert i T
    have first := ih (fun j hj => h j (ins hj)) (fun j hj => hF j (ins hj))
      (fun j hj => hG j (ins hj)) (fun j hj => hD j (ins hj))
    have second := term p hr V y G z T (fun j hj => h j (ins hj))
      (fun j hj => hG j (ins hj))
    have split : atom 0 z * ∏ j ∈ insert i T, F j - atom 0 z * ∏ j ∈ insert i T, G j =
        (atom 0 z * ∏ j ∈ T, F j - atom 0 z * ∏ j ∈ T, G j) * F i +
          (atom 0 z * ∏ j ∈ T, G j) * (F i - G i) := by
      rw [prod_insert hi,prod_insert hi]
      ring
    have ai := mem_insert_self i T
    rcases hF i ai with e|small
    · rw [split,e,sub_self,mul_zero,add_zero]
      exact (attach p hr (h i ai) _ _).trans (mul_le_of_le_one_right (nonneg _ _) (hG i ai) |>.trans first)
    rw [split]
    refine (addCost _ _ _).trans ?_
    refine (add_le_add ((attach p hr (h i ai) _ _).trans
      (mul_le_mul first small (nonneg _ _) (by positivity)))
      ((attach p hr (h i ai) _ _).trans
      (mul_le_mul second (hD i ai) (nonneg _ _) (by positivity)))).trans_eq ?_
    field_simp
    ring

theorem partial_variation (F : α → L → AbsoluteSeries.A (J →₀ ℕ))
    (hπ : ∀ x y, r * dist (rebase x) (rebase y) ≤ μ * dist x y)
    (hm : 0 ≤ μ) {q ε : ℝ} (room : q < 1) (he : 0 ≤ ε)
    (hF : ∀ a, ∀ i ∈ s a, F a i = B a i ∨ cost (w p hr {rebase (b a i)}) (F a i) ≤ q)
    (hB : ∀ a, ∀ i ∈ s a, cost (w p hr {rebase (b a i)}) (B a i) ≤ 1)
    (hD : ∀ a, ∀ i ∈ s a, cost (w p hr {rebase (b a i)}) (F a i-B a i) ≤ ε)
    {K : ℝ} (old : HasSum (fun a => exp (μ * diam (base U s b a)) * ‖c a‖) K) :
    cost (w p hr (rebase '' U)) ((∑' a, value s c F a) - ∑' a, value s c B a) ≤
      K * (ε/(1-q)) := by
  have h1 := sub_pos.mpr room
  have geo : ∀ x y, r * dist (rebase x) (rebase y) + 0 * dist x y ≤ μ * dist x y :=
    by simpa using hπ
  have f := (substitute p hr rebase U s b c F geo hm le_rfl
    (fun a i hi => (hF a i hi).elim (fun e => e.symm ▸ hB a i hi) (fun k => k.trans room.le)) old).1
  have g := (substitute p hr rebase U s b c B geo hm le_rfl hB old).1
  apply sumLimit _ (f.hasSum.sub g.hasSum) (old.mul_right _) (fun _ => by positivity)
  intro a
  have inc : U ⊆ base U s b a := Set.subset_union_left
  apply (forget p hr (Set.image_mono (f := rebase) inc) _).trans
  apply (frozen p hr _ (fun i => rebase (b a i)) (F a) (B a) (c a) (s a)
    (fun i hi => Set.mem_image_of_mem _ (Or.inr ⟨i,hi,rfl⟩)) room he
    (hF a) (hB a) (hD a)).trans
  have h := shrink hr rebase (base U s b a) geo hm
  rw [zero_mul, add_zero] at h
  gcongr

end
end YMCS.RowSubstitution
