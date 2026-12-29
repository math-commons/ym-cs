import Coefficients

/-!
Finite bookkeeping for the exponential and deletion estimates.
Positive weights of individual occurrences are built into their complex
coefficients. An optional extra counter records the power gain used in (4a).
-/

open Finset AddMonoidAlgebra YMCS.Coefficients

namespace YMCS.Counters

structure Counter (d : ℕ) where
  val : ℕ
  le : val ≤ d
  deriving DecidableEq

variable {d : ℕ}

theorem eq {x y : Counter d} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance : Fintype (Counter d) :=
  Fintype.ofEquiv (Fin (d+1)) {
    toFun := fun i => ⟨i, Nat.le_of_lt_succ i.isLt⟩
    invFun := fun i => ⟨i.val, Nat.lt_succ_of_le i.le⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

instance : Zero (Counter d) := ⟨⟨0, Nat.zero_le _⟩⟩
instance : Add (Counter d) :=
  ⟨fun x y => ⟨min (x.val+y.val) d, min_le_right _ _⟩⟩

instance : AddCommMonoid (Counter d) where
  zero_add x := by
    apply eq
    change min (0+x.val) d = x.val
    exact (by simpa using min_eq_left x.le)
  add_zero x := by
    apply eq
    change min (x.val+0) d = x.val
    exact min_eq_left x.le
  add_assoc x y z := by
    apply eq
    change min (min (x.val+y.val) d + z.val) d =
      min (x.val + min (y.val+z.val) d) d
    omega
  add_comm x y := by
    apply eq
    change min (x.val+y.val) d = min (y.val+x.val) d
    rw [Nat.add_comm]
  nsmul := nsmulRec

def clip (d : ℕ) : ℕ →+ Counter d where
  toFun n := ⟨min n d, min_le_right _ _⟩
  map_zero' := by apply eq; exact Nat.min_eq_left (Nat.zero_le _)
  map_add' m n := by
    apply eq
    change min (m+n) d = min (min m d + min n d) d
    omega

variable {ι : Type*}

def record (d : ℕ) : (ι → ℕ) →+ (ι → Counter d) where
  toFun f i := clip d (f i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem exact_below (f g : ι → ℕ) (small : ∀ i, g i < d) :
    record d f = record d g ↔ f = g := by
  refine ⟨fun h => funext fun i => ?_, congrArg _⟩
  have val : min (f i) d = min (g i) d :=
    congrArg Counter.val (congrFun h i)
  have := small i
  omega

theorem read_sum {κ : Type*} (s : Finset κ) (f : κ → ι → ℕ)
    (g : ι → ℕ) (small : ∀ i, g i < d) :
    (∑ k ∈ s, record d (f k)) = record d g ↔ ∑ k ∈ s, f k = g := by
  rw [← map_sum, exact_below _ _ small]

/-- A second, independent counter is permitted for the clipped Taylor weight. -/
noncomputable abbrev gain (M : Type*) [AddCommMonoid M] (d : ℕ)
    (q : ℝ) (hq : 1 ≤ q) : Weight (M × Counter d) where
  w a := q^a.2.val
  unit := pow_zero _
  pos a := pow_pos (by linarith) _
  sub i j := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hq (min_le_left _ _)


open scoped Classical

theorem read_polynomial {κ : Type*} (s : Finset κ) (v : κ → ι → ℕ)
    (z : κ → ℂ) (g : ι → ℕ) (small : ∀ i, g i < d) :
    (∑ k ∈ s, single (record d (v k)) (z k)).coeff (record d g) =
      ∑ k ∈ s, if v k = g then z k else 0 := by
  classical
  rw [coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl (fun k _ => ?_)
  rw [coeff_single, Finsupp.single_apply, exact_below _ _ small]

/-- The estimate holds for every finite selection of exact monomials
even when all terms in the overflow bins are discarded. -/
theorem selected [Fintype ι] [DecidableEq ι] [Weight (ι → Counter d)]
    (s : Finset (ι → ℕ)) (small : ∀ m ∈ s, ∀ i, m i < d)
    (x : AddMonoidAlgebra ℂ (ι → Counter d)) :
    ∑ m ∈ s, Weight.w (record d m) * ‖x.coeff (record d m)‖ ≤ ‖x‖ := by
  have inj : Set.InjOn (record (ι := ι) d) s := by
    intro a _ b hb hab
    exact (exact_below a b (small b hb)).mp hab
  have h := extract (s.image (record d)) x
  rwa [sum_image inj] at h


/-- For the polynomial tail bound the weight grows until a chosen
order. It is applied to a whole list before using multiplication. -/
noncomputable abbrev taylor {ι : Type*} [Fintype ι] (d h : ℕ)
    (p : ι → ℕ) (q : ℝ) (hq : 1 ≤ q) : Weight (ι → Counter d) where
  w a := q^min h (∑ i, p i * (a i).val)
  unit := by
    have z : (0 : Counter d).val = 0 := rfl
    simp [z]
  pos a := pow_pos (by linarith) _
  sub a b := by
    rw [← pow_add]
    apply pow_le_pow_right₀ hq
    have step : ∑ i, p i * ((a+b) i).val ≤
        (∑ i, p i * (a i).val) + ∑ i, p i * (b i).val := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ (min_le_left _ _)
    omega

theorem taylor_read {ι : Type*} [Fintype ι] (h : ℕ) (p : ι → ℕ)
    (q : ℝ) (hq : 1 ≤ q) (g : ι → ℕ) (small : ∀ i, g i < d) :
    (taylor d h p q hq).w (record d g) = q^min h (∑ i, p i * g i) := by
  have read (i : ι) : (record d g i).val = g i := min_eq_left (small i).le
  change q^min h (∑ i, p i * (record d g i).val) = _
  simp only [read]

end YMCS.Counters
