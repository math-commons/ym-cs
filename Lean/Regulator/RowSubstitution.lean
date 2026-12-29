import SpatialCost

/-!
# Substitution in a rooted series on a finite torus

A_j is the row of an input angle divided by the old Taylor radius.
The original coefficient contains that radius for every slot. Repeated
slots have separate indices. The common set of old bases is retained
until the last multiplication. There is no factor per incidence.
-/

namespace YMCS.RowSubstitution
open SpatialCost AbsoluteSeries Finset Metric Real
noncomputable section

variable {Y J L : Type*} [PseudoMetricSpace Y] [Finite Y] (p : J → Y)
  {r : ℝ} (hr : 0 ≤ r)

def w (U : Set Y) : Weight (J →₀ ℕ) where
  val m := exp (r * diam (U ∪ p '' (m.support : Set J)))
  unit _ := one_le_exp (mul_nonneg hr diam_nonneg)
  finite := ⟨exp (r * diam (Set.univ : Set Y)), fun _ =>
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (diam_mono (Set.subset_univ _) (Set.toFinite _).isBounded) hr)⟩

theorem attach {U : Set Y} {y : Y} (hy : y ∈ U) (A B : AbsoluteSeries.A (J →₀ ℕ)) :
    cost (w p hr U) (A*B) ≤ cost (w p hr U) A * cost (w p hr {y}) B := by
  classical
  refine multiply _ _ _ ?_ _ _
  intro m n
  change exp (_ * diam _) ≤ exp (_ * diam _) * exp (_ * diam _)
  rw [← exp_add, ← mul_add]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hr
  refine le_trans (diam_mono ?_ (Set.toFinite _).isBounded)
    (diam_union' ⟨y, Or.inl hy, Or.inl rfl⟩)
  rintro z (hz | ⟨a,ha,rfl⟩)
  · exact Or.inl (Or.inl hz)
  · rcases mem_union.mp (Finsupp.support_add ha) with h|h
    · exact Or.inl (Or.inr ⟨a,h,rfl⟩)
    · exact Or.inr (Or.inr ⟨a,h,rfl⟩)

theorem forget {U V : Set Y} (h : U ⊆ V) (A : AbsoluteSeries.A (J →₀ ℕ)) :
    cost (w p hr U) A ≤ cost (w p hr V) A := by
  refine (converges _ _).tsum_le_tsum ?_ (converges _ _)
  intro m
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (diam_mono (Set.union_subset_union_left _ h) (Set.toFinite _).isBounded) hr)

theorem term (U : Set Y) (b : L → Y) (A : L → AbsoluteSeries.A (J →₀ ℕ))
    (c : ℂ) (s : Finset L) (h : ∀ i ∈ s, b i ∈ U)
    (hA : ∀ i ∈ s, cost (w p hr {b i}) (A i) ≤ 1) :
    cost (w p hr U) (atom 0 c * ∏ i ∈ s, A i) ≤ exp (r * diam U) * ‖c‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,mul_one,atomCost]
    simp [w]
  | @insert i s hi ih =>
    have h' := h i (mem_insert_self ..)
    rw [prod_insert hi, mul_comm (A i), ← mul_assoc]
    refine (attach p hr h' _ _).trans ?_
    refine (mul_le_of_le_one_right (nonneg _ _) (hA i (mem_insert_self ..))).trans ?_
    exact ih (fun j hj => h j (mem_insert_of_mem hj))
      (fun j hj => hA j (mem_insert_of_mem hj))

variable {X : Type*} [PseudoMetricSpace X] [Finite X] (rebase : X → Y)
    {μ γ : ℝ}

omit [Finite Y] in
include hr in
theorem shrink (s : Set X)
    (hrebase : ∀ x y, r * dist (rebase x) (rebase y) + γ * dist x y ≤ μ * dist x y)
    (hg : γ ≤ μ) :
    r * diam (rebase '' s) + γ * diam s ≤ μ * diam s := by
  by_cases z : r = 0
  · rw [z,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_right hg diam_nonneg
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm z)
  have d : diam (rebase '' s) ≤ ((μ-γ)*diam s)/r := by
    apply diam_le_of_forall_dist_le (div_nonneg
      (mul_nonneg (sub_nonneg.mpr hg) diam_nonneg) hr)
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [le_div_iff₀ hp]
    have t := mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem (Set.toFinite _).isBounded ha hb) (sub_nonneg.mpr hg)
    linarith only [t,hrebase a b]
  linarith only [(le_div_iff₀ hp).mp d]

variable {α : Type*}
  (U : Set X) (s : α → Finset L) (b : α → L → X) (c : α → ℂ)
  (B : α → L → AbsoluteSeries.A (J →₀ ℕ))

def base (a : α) := U ∪ b a '' (s a : Set L)

def value (a : α) := atom 0 (c a) * ∏ i ∈ s a, B a i

/-- Use r = 3μ and γ ≤ μ - 3μ/l with the ordinary change of grid
units. The anchor and all marks lie in U. This applies to any series
given by a summable family of monomials, including nonsymmetric lists. -/
theorem substitute
    (hπ : ∀ x y, r * dist (rebase x) (rebase y) + γ * dist x y ≤ μ * dist x y)
    (hg : γ ≤ μ) (hn : 0 ≤ γ)
    (hB : ∀ a, ∀ i ∈ s a, cost (w p hr {rebase (b a i)}) (B a i) ≤ 1)
    {K : ℝ} (old : HasSum (fun a => exp (μ * diam (base U s b a)) * ‖c a‖) K) :
    Summable (value s c B) ∧
    exp (γ * diam U) * cost (w p hr (rebase '' U)) (∑' a, value s c B a) ≤ K := by
  have estimate (a : α) : cost (w p hr (rebase '' U)) (value s c B a) ≤
      (exp (μ * diam (base U s b a)) * ‖c a‖) / exp (γ * diam U) := by
    have sub : U ⊆ base U s b a := Set.subset_union_left
    apply (forget p hr (Set.image_mono (f := rebase) sub) _).trans
    apply (term p hr _ (fun i => rebase (b a i)) (B a) (c a) (s a)
      (fun i hi => Set.mem_image_of_mem _ (Or.inr ⟨i,hi,rfl⟩)) (hB a)).trans
    rw [le_div_iff₀ (exp_pos _),mul_right_comm,← exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply exp_le_exp.mpr
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (diam_mono sub (Set.toFinite _).isBounded) hn)) (shrink hr rebase _ hπ hg)
  have f := old.div_const (exp (γ * diam U))
  have hs : Summable (value s c B) :=
    f.summable.of_norm_bounded fun a => (boundNorm _ _).trans (estimate a)
  refine ⟨hs,?_⟩
  rw [mul_comm,← le_div_iff₀ (exp_pos _)]
  exact sumLimit _ hs.hasSum f (fun _ => by positivity) estimate

/-- One of the two maps may reach the edge of the old ball. The
strict inequality on the other map is used once in a geometric sum. -/
theorem change (V : Set Y) (y : L → Y) (F G : L → AbsoluteSeries.A (J →₀ ℕ))
    (z : ℂ) (T : Finset L) (h : ∀ i ∈ T, y i ∈ V)
    {q ε : ℝ} (room : q < 1) (he : 0 ≤ ε)
    (hF : ∀ i ∈ T, cost (w p hr {y i}) (F i) ≤ q)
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
    rw [split]
    refine (addCost _ _ _).trans ?_
    refine (add_le_add ((attach p hr (h i ai) _ _).trans
      (mul_le_mul first (hF i ai) (nonneg _ _) (by positivity)))
      ((attach p hr (h i ai) _ _).trans
      (mul_le_mul second (hD i ai) (nonneg _ _) (by positivity)))).trans_eq ?_
    field_simp
    ring

theorem variation (F : α → L → AbsoluteSeries.A (J →₀ ℕ))
    (hπ : ∀ x y, r * dist (rebase x) (rebase y) ≤ μ * dist x y)
    (hm : 0 ≤ μ) {q ε : ℝ} (room : q < 1) (he : 0 ≤ ε)
    (hF : ∀ a, ∀ i ∈ s a, cost (w p hr {rebase (b a i)}) (F a i) ≤ q)
    (hB : ∀ a, ∀ i ∈ s a, cost (w p hr {rebase (b a i)}) (B a i) ≤ 1)
    (hD : ∀ a, ∀ i ∈ s a, cost (w p hr {rebase (b a i)}) (F a i-B a i) ≤ ε)
    {K : ℝ} (old : HasSum (fun a => exp (μ * diam (base U s b a)) * ‖c a‖) K) :
    cost (w p hr (rebase '' U)) ((∑' a, value s c F a) - ∑' a, value s c B a) ≤
      K * (ε/(1-q)) := by
  have h1 := sub_pos.mpr room
  have geo : ∀ x y, r * dist (rebase x) (rebase y) + 0 * dist x y ≤ μ * dist x y :=
    by simpa using hπ
  have f := (substitute p hr rebase U s b c F geo hm le_rfl
    (fun a i hi => (hF a i hi).trans room.le) old).1
  have g := (substitute p hr rebase U s b c B geo hm le_rfl hB old).1
  apply sumLimit _ (f.hasSum.sub g.hasSum) (old.mul_right _) (fun _ => by positivity)
  intro a
  have inc : U ⊆ base U s b a := Set.subset_union_left
  apply (forget p hr (Set.image_mono (f := rebase) inc) _).trans
  apply (change p hr _ (fun i => rebase (b a i)) (F a) (B a) (c a) (s a)
    (fun i hi => Set.mem_image_of_mem _ (Or.inr ⟨i,hi,rfl⟩)) room he
    (hF a) (hB a) (hD a)).trans
  have h := shrink hr rebase (base U s b a) geo hm
  rw [zero_mul, add_zero] at h
  gcongr

end
end YMCS.RowSubstitution
