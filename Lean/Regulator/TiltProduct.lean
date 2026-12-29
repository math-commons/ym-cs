import MarkedIntegral

/-!
# Mixed versus independent exponential generating functions

Each deletion costs at most one on the logarithmic scale. Moving it
past other tags costs an extra small factor. This proof uses only the
individual principal logarithms.
-/
namespace YMCS.TiltProduct
open Finset Real MarkedIntegral MeasureTheory
noncomputable section

variable {τ : Type*} [DecidableEq τ] {Z : Finset τ → ℂ} {a b : ℝ}

def term (Z : Finset τ → ℂ) (i : τ) := Z {i} / Z ∅
def step (Z : Finset τ → ℂ) (S : Finset τ) (i : τ) := Z (insert i S) / Z S

structure Test (Z : Finset τ → ℂ) (a b : ℝ) : Prop where
  nz : ∀ s, Z s ≠ 0
  pos : 0 ≤ b
  small : b ≤ 1
  price : ∀ s i, i ∉ s → ‖Complex.log (step Z s i)‖ ≤ a
  diff : ∀ s i, i ∉ s → ‖Complex.log (step Z s i) - Complex.log (term Z i)‖ ≤ b

theorem point (H : Test Z a b) (s : Finset τ) (i : τ) (hi : i ∉ s) :
    ‖step Z s i‖ ≤ exp a := by
  have n : step Z s i ≠ 0 := div_ne_zero (H.nz _) (H.nz _)
  have e := (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (H.price s i hi))
  rwa [Complex.exp_log n] at e

theorem increment (H : Test Z a b) (s : Finset τ) (i : τ) (hi : i ∉ s) :
    ‖step Z s i - term Z i‖ ≤ 2 * b * exp a := by
  have n : step Z s i ≠ 0 := div_ne_zero (H.nz _) (H.nz _)
  have m : term Z i ≠ 0 := div_ne_zero (H.nz _) (H.nz _)
  have d := H.diff s i hi
  have e : step Z s i - term Z i =
      (Complex.exp (Complex.log (step Z s i) - Complex.log (term Z i))-1) * term Z i := by
    rw [Complex.exp_sub,Complex.exp_log n,Complex.exp_log m,sub_mul,div_mul_cancel₀ _ m,one_mul]
  rw [e,norm_mul]
  exact mul_le_mul ((Complex.norm_exp_sub_one_le (d.trans H.small)).trans
    (mul_le_mul_of_nonneg_left d (by norm_num))) (point H ∅ i (notMem_empty _))
      (norm_nonneg _) (mul_nonneg (by norm_num) H.pos)

theorem together (H : Test Z a b) (S : Finset τ) :
    ‖Z S / Z ∅ - ∏ i ∈ S, term Z i‖ ≤ 2*S.card*b* exp a ^ S.card := by
  have b0 := H.pos
  induction S using Finset.induction_on with
  | empty => simp [div_self (H.nz ∅)]
  | @insert i s hi ih =>
    let T := ∏ j ∈ s, term Z j
    have t : ‖T‖ ≤ exp a ^ s.card := by
      unfold T
      rw [norm_prod,← prod_const]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ =>
        point H ∅ j (notMem_empty _))
    have e : Z (insert i s) / Z ∅ - ∏ j ∈ insert i s, term Z j =
        step Z s i * (Z s / Z ∅ - T) + (step Z s i - term Z i) * T := by
      rw [prod_insert hi,step]
      change _ - term Z i * T = _
      have same : Z (insert i s) / Z s * (Z s / Z ∅) = Z (insert i s) / Z ∅ := by
        rw [← mul_div_assoc,div_mul_cancel₀ _ (H.nz s)]
      rw [mul_sub,sub_mul,same]
      ring
    rw [e,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,pow_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (point H s i hi) ih (norm_nonneg _) (by positivity))
      (mul_le_mul (increment H s i hi) t (norm_nonneg _) (by positivity))).trans_eq ?_
    ring

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (W : Ω → ℂ)
    (F : τ → Ω → ℂ)

def gen (z : τ → ℂ) (s : Finset τ) := ∫ x, W x * tilt F s z x ∂ν
def law (x : Ω) := W x / ∫ y, W y ∂ν

omit [DecidableEq τ] in
theorem normalized (s : Finset τ) (z : τ → ℂ) :
    (∫ x, law ν W x * tilt F s z x ∂ν) = gen ν W F z s / gen ν W F z ∅ := by
  simp only [law,gen,tilt,prod_empty,mul_one,div_mul_eq_mul_div,integral_div]

omit [DecidableEq τ] in
theorem single (i : τ) (z : τ → ℂ) :
    response ν (law ν W) (F i) (z i) = term (gen ν W F z) i := by
  rw [term,← normalized]
  simp [response,tilt]

omit [DecidableEq τ] in
theorem shift (s : Finset τ) (z c : τ → ℂ) :
    (∫ x, law ν W x * tilt (fun i x => F i x + c i) s z x ∂ν) =
      (∏ i ∈ s, Complex.exp (z i*c i)) *
      (gen ν W F z s / gen ν W F z ∅) := by
  rw [← normalized,← integral_const_mul]
  simp only [tilt,mul_add,Complex.exp_add,prod_mul_distrib]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by ring

theorem moments (s : Finset τ)
    (h : Integrable W ν) (f : ∀ i, Bounded (F i))
    (c : τ → ℂ) {K : ℝ} (size : ∀ i, ‖c i‖ ≤ K)
    (test : ∀ z : τ → ℂ, (∀ i, ‖z i‖ = 1) → Test (gen ν W F z) a b) :
    ‖(∫ x, law ν W x * ∏ i ∈ s, (F i x + c i) ∂ν) -
      ∏ i ∈ s, ∫ x, law ν W x * (F i x + c i) ∂ν‖ ≤
        exp K ^ s.card * (2*s.card*b*exp a ^ s.card) := by
  let D (i : τ) (x : Ω) := F i x + c i
  have bd (i : τ) : Bounded (D i) := by
    obtain ⟨C,hC,g⟩ := (f i).bound
    exact ⟨(f i).meas.add measurable_const,C+‖c i‖,by positivity,
      fun x => (norm_add_le _ _).trans (add_le_add (g x) le_rfl)⟩
  have u : Integrable (law ν W) ν := h.div_const _
  rw [← one_mul (∏ i ∈ s, ∫ x, law ν W x * (F i x + c i) ∂ν)]
  apply extract D bd s u u
  intro z hz
  have split (i : τ) : response ν (law ν W) (D i) (z i) =
      Complex.exp (z i*c i) * term (gen ν W F z) i := by
    simpa only [response,tilt,prod_singleton,D,term] using shift ν W F {i} z c
  have ep : ‖∏ i ∈ s, Complex.exp (z i*c i)‖ ≤ exp K ^ s.card := by
    rw [norm_prod,← prod_const]
    refine prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ =>
      (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_))
    rw [norm_mul,hz,one_mul]
    exact size i
  unfold D at *
  simp_rw [one_mul,shift,split,prod_mul_distrib,← mul_sub,norm_mul]
  exact mul_le_mul ep (together (test z hz) s) (norm_nonneg _) (by positivity)

end
end YMCS.TiltProduct
