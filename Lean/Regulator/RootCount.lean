import CountableRows

/-!
# Counting anchors in output cells

The displacement map may be chosen anew at every high position, e.g.
centered lifts on a rectangular torus of any side counts. Its finite
type index includes all step residues and anchor types.
-/

namespace YMCS.RootCount
open Finset Real
noncomputable section

theorem line {q : ℝ} (nn : 0 ≤ q) (lt : q < 1) (F : Finset ℤ) :
    ∑ n ∈ F, q^n.natAbs ≤ (1+q)/(1-q) := by
  have h := hasSum_geometric_of_lt_one nn lt
  have g : HasSum (fun n : ℤ => q^n.natAbs) ((1+q)/(1-q)) := by
    convert h.int_rec (h.mul_left q) using 1
    · funext n
      cases n with
      | ofNat n => rfl
      | negSucc n => exact pow_succ' q n
    · rw [div_eq_mul_inv,add_mul,one_mul]
  exact (g.summable.sum_le_tsum F fun n _ => pow_nonneg nn _).trans_eq g.tsum_eq

def price (N : ℕ) (μ c : ℝ) :=
  N * exp (μ*c) * ((1+exp (-μ/3))/(1-exp (-μ/3)))^3

theorem shells {Y : Type*} [Fintype Y] {N : ℕ} {μ c : ℝ}
    (hp : 0 < μ) (d : Y → ℝ) (p : Y → Fin N × (Fin 3 → ℤ))
    (one : Function.Injective p)
    (bound : ∀ y i, (((p y).2 i).natAbs : ℝ) ≤ d y + c) :
    ∑ y, exp (-μ*d y) ≤ price N μ c := by
  classical
  let q := exp (-μ/3)
  have nn : 0 ≤ q := (exp_pos _).le
  have lt : q < 1 := exp_lt_one_iff.mpr (by linarith)
  let s := fun i => univ.image fun y => (p y).2 i
  let w : (Fin 3 → ℤ) → ℝ := fun x => ∏ i, q^(x i).natAbs
  have cube : ∑ x ∈ Fintype.piFinset s, w x ≤ ((1+q)/(1-q))^3 := by
    unfold w
    rw [← prod_univ_sum s (fun _ n => q^n.natAbs)]
    refine (prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => pow_nonneg nn _))
      (fun i _ => line nn lt (s i))).trans_eq ?_
    simp [div_pow]
  have sub : univ.image p ⊆ univ ×ˢ Fintype.piFinset s := by
    intro z hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr
      (fun i => mem_image_of_mem _ (mem_univ y))⟩
  calc
    _ ≤ ∑ y, exp (μ*c)*w (p y).2 := by
      apply sum_le_sum
      intro y _
      unfold w q
      simp_rw [← exp_nat_mul]
      rw [← Real.exp_sum,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h : ∑ _i : Fin 3, (d y+c)*(-μ/3) ≤
          ∑ i, (((p y).2 i).natAbs : ℝ)*(-μ/3) := by
        exact sum_le_sum fun i _ =>
          mul_le_mul_of_nonpos_right (bound y i) (by linarith)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
      linarith
    _ = ∑ z ∈ univ.image p, exp (μ*c)*w z.2 := by rw [sum_image one.injOn]
    _ ≤ ∑ z ∈ (univ : Finset (Fin N)) ×ˢ Fintype.piFinset s, exp (μ*c)*w z.2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => mul_nonneg (exp_pos _).le
        (prod_nonneg (fun _ _ => pow_nonneg nn _)))
    _ = N * exp (μ*c) * ∑ x ∈ Fintype.piFinset s, w x := by
      rw [sum_product]
      simp only [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
      rw [mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left cube (by positivity)

open Vertices CountableRows

variable {ι α E R Y : Type*} [LinearOrder ι] [Fintype ι]
  [NormedAddCommGroup E] [MeasurableSpace E] [NormedCommRing R]
  [Fintype Y] [DecidableEq Y]
  (V : Input ι α E R) (P : Parameters)

/-- The coefficient bound b includes all the background radii.
The exponent d-p is 2 on the classical rows and 0 otherwise. -/
def anchorWeight (μ : ℝ) (b D : α → ℝ) (a : α) :=
  exp (3*μ*D a)*b a*(exp 8*P.r)^V.d a/P.r^(V.d a-V.p a)

structure Budget (μ c : ℝ) (N m : ℕ) (M : ℝ) (root : α → Y)
    (d : ι → Y → ℝ) (b D : α → ℝ) : Prop where
  rate : 0 < μ
  nn : 0 ≤ M
  cost : exp (8*m)*M*price N μ c ≤ P.C
  supports : ∀ a, (V.S a).card ≤ V.d a + m
  map : ∀ i, ∃ p : Y → Fin N × (Fin 3 → ℤ), Function.Injective p ∧
    ∀ y j, (((p y).2 j).natAbs : ℝ) ≤ d i y + c
  dist : ∀ a, ∀ i ∈ V.S a, d i (root a) ≤ D a
  coef : ∀ a, ‖V.coeff a‖ ≤ b a*exp (2*μ*D a)
  anchors : ∀ (F : Finset α) y, (∑ a ∈ F with root a = y, anchorWeight V P μ b D a) ≤ M

omit [LinearOrder ι] [Fintype ι] in
theorem term {μ r D b : ℝ} (a : α) {m : ℕ} (hp : 0 < μ)
    (card : (V.S a).card ≤ V.d a + m) (hd : r ≤ D)
    (coef : ‖V.coeff a‖ ≤ b*exp (2*μ*D)) :
    exp (8*(V.S a).card)*V.charge P a ≤
      exp (8*m) * exp (-μ*r) *
        (exp (3*μ*D)*b*(exp 8*P.r)^V.d a/P.r^(V.d a-V.p a)) := by
  have nn := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans coef) (exp_pos _)
  have dp : V.p a ≤ V.d a := by rcases V.extra a with k|k <;> omega
  have rp := P.rp
  have h : P.r ^ V.d a = P.r ^ V.p a * P.r ^ (V.d a-V.p a) := by
    rw [← pow_add,Nat.add_sub_of_le dp]
  have bound : ((V.S a).card : ℝ) ≤ V.d a + (m:ℝ) := by exact_mod_cast card
  unfold Input.charge
  calc
    _ ≤ exp (8*(V.S a).card)*(b*exp (2*μ*D)*P.r^V.p a) := by gcongr
    _ = exp (8*(V.S a).card + 2*μ*D)*(b*P.r^V.p a) := by rw [exp_add]; ring
    _ ≤ exp (8*m + -μ*r + 3*μ*D + (V.d a:ℝ)*8) * (b*P.r^V.p a) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hd hp.le]
    _ = _ := by
      rw [mul_pow,h,exp_add,exp_add,exp_add,exp_nat_mul]
      field_simp

variable {V P} {μ c : ℝ} {N m : ℕ} {M : ℝ}
  {root : α → Y} {d : ι → Y → ℝ} {b D : α → ℝ}

omit [Fintype ι] in
theorem row (H : Budget V P μ c N m M root d b D) : Row V P := by
  intro F i
  let J := F.filter fun a => i ∈ V.S a
  obtain ⟨p,one,bound⟩ := H.map i
  rw [← sum_fiberwise J root]
  refine le_trans ?_ H.cost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (shells H.rate (d i) p one bound) (mul_nonneg (exp_pos _).le H.nn))
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  calc
    _ ≤ ∑ a ∈ J with root a = y,
          exp (8*m) * exp (-μ*d i y) * anchorWeight V P μ b D a := by
      apply sum_le_sum
      intro a ha
      obtain ⟨aj,rfl⟩ := mem_filter.mp ha
      exact term V P a H.rate (H.supports a) (H.dist a i (mem_filter.mp aj).2) (H.coef a)
    _ ≤ exp (8*m) * exp (-μ*d i y) * M := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (H.anchors J y) (by positivity)
    _ = _ := mul_right_comm _ _ _

end
end YMCS.RootCount
