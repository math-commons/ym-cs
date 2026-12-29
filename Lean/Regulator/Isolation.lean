import Occurrence

/-!
A two-point average separates any two distinct occurrence multisets.
Successive averages kill any finite list of unwanted coefficients
without increasing the remaining absolute sum.
-/

namespace YMCS.Isolation

open Occurrence Finset Filter
open scoped Topology
noncomputable section

variable {α : Type*}

theorem phase {m n : ℕ} (hne : m ≠ n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^m = -(z^n) := by
  let w : ℂ := ((Real.pi / ((m:ℝ) - n) : ℝ) : ℂ) * Complex.I
  have h : (m:ℂ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have id : (m:ℂ)*w - n*w = Real.pi * Complex.I := by
    dsimp [w]
    push_cast
    rw [← sub_mul]
    field_simp
  refine ⟨Complex.exp w,?_,?_⟩
  · simp only [w,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
      mul_zero,zero_mul,sub_zero,Real.exp_zero]
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  have eq := congrArg Complex.exp id
  rw [Complex.exp_sub,Complex.exp_pi_mul_I,div_eq_iff (Complex.exp_ne_zero _),
    neg_one_mul] at eq
  exact eq

theorem pulse (i : α) (z : ℂ) (m : α →₀ ℕ) [DecidableEq α] :
    power (fun j => if j = i then z else 1) m = z^(m i) := by
  rw [power,Finsupp.prod,prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    simp [Finsupp.notMem_support_iff.mp hi]

theorem separate {m n : α →₀ ℕ} (hne : m ≠ n) :
    ∃ u : α → ℂ, (∀ i, ‖u i‖ = 1) ∧ power u m = -power u n := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ n i := by
    by_contra! bad
    exact hne (Finsupp.ext bad)
  obtain ⟨z,hz,f⟩ := phase hi
  refine ⟨fun j => if j = i then z else 1,?_,by rw [pulse,pulse,f]⟩
  intro j
  dsimp only
  split
  · exact hz
  · exact norm_one

theorem mul_power (u v : α → ℂ) (m : α →₀ ℕ) :
    power (u*v) m = power u m * power v m := by
  simp only [power,Pi.mul_apply,mul_pow,Finsupp.prod_mul]

theorem norm_power {u : α → ℂ} (hu : ∀ i, ‖u i‖ = 1) (m : α →₀ ℕ) :
    ‖power u m‖ = 1 := by
  simp [power,Finsupp.prod,norm_prod,hu]

def Vanishes (c : (α →₀ ℕ) → ℂ) :=
  ∀ u : α → ℂ, (∀ i, ‖u i‖ = 1) → HasSum (fun m => power u m * c m) 0

theorem rotate {c : (α →₀ ℕ) → ℂ} (h : Vanishes c) (m : α →₀ ℕ)
    (u : α → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    Vanishes (fun i => (power u m + power u i) / (2 * power u m) * c i) := by
  intro v hv
  have hs := ((h v hv).mul_left (power u m)).add
    (h (u*v) (fun i => by simp [hu,hv]))
  have a := hs.mul_left ((2*power u m)⁻¹)
  simp only [mul_zero,zero_add] at a
  apply a.congr_fun
  intro i
  rw [mul_power]
  ring

theorem isolate {c : (α →₀ ℕ) → ℂ} (h : Vanishes c)
    (m : α →₀ ℕ) (F : Finset (α →₀ ℕ)) :
    ∃ d : (α →₀ ℕ) → ℂ, Vanishes d ∧ d m = c m ∧
      (∀ i, ‖d i‖ ≤ ‖c i‖) ∧ ∀ i ∈ F, i ≠ m → d i = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨c,h,rfl,fun _ => le_rfl,by simp⟩
  | insert i s _ ih =>
    obtain ⟨d,hd,hm,hn,hz⟩ := ih
    by_cases hi : m = i
    · subst i
      exact ⟨d,hd,hm,hn,fun j hj ne => hz j ((mem_insert.mp hj).resolve_left ne) ne⟩
    obtain ⟨u,hu,he⟩ := separate hi
    refine ⟨_,rotate hd m u hu,?_,?_,?_⟩
    · have hnz : 2 * power u m ≠ 0 := mul_ne_zero (by norm_num)
        (norm_ne_zero_iff.mp (by rw [norm_power hu m]; norm_num))
      rw [← two_mul,div_self hnz,one_mul,hm]
    · intro j
      rw [norm_mul]
      apply le_trans _ (hn j)
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [norm_div,norm_mul,norm_power hu m,mul_one]
      have e := norm_add_le (power u m) (power u j)
      rw [norm_power hu m,norm_power hu j] at e
      norm_num
      linarith
    · intro j hj hjm
      rcases mem_insert.mp hj with rfl | hs
      · simp [he]
      · rw [hz j hs hjm,mul_zero]

theorem unique {c : (α →₀ ℕ) → ℂ} (h : Vanishes c)
    (summed : Summable (fun i => ‖c i‖)) (m : α →₀ ℕ) : c m = 0 := by
  classical
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto (tendsto_tsum_compl_atTop_zero (fun i => ‖c i‖))
  filter_upwards [eventually_ge_atTop ({m} : Finset (α →₀ ℕ))] with F hF
  obtain ⟨d,hd,hm,hn,hz⟩ := isolate h m F
  have hs : HasSum d 0 := by
    simpa [power,Finsupp.prod] using hd (fun _ => 1) (fun _ => norm_one)
  have eq := hs.summable.sum_add_tsum_compl (s := F)
  rw [hs.tsum_eq,sum_eq_single_of_mem m (hF (mem_singleton_self _)) hz,hm] at eq
  have tail := eq_neg_of_add_eq_zero_left eq
  rw [tail,norm_neg]
  exact tsum_of_norm_bounded (summed.subtype _).hasSum (fun j => hn j)

variable [DecidableEq α]

def keep (S : Finset α) (u : α → ℂ) (i : α) := if i ∈ S then u i else 0

theorem disk (S : Finset α) (u : α → ℂ) (hu : ∀ i, ‖u i‖ = 1) (a : α) :
    ‖keep S u a‖ ≤ 1 := by
  unfold keep
  split
  · exact (hu a).le
  · simp

theorem project (S : Finset α) (u : α → ℂ) (m : α →₀ ℕ) :
    power (keep S u) m = if m.support ⊆ S then power u m else 0 := by
  split
  · next h =>
    simp only [power,Finsupp.prod]
    apply prod_congr rfl
    intro i hi
    simp [keep,h hi]
  · next h =>
    obtain ⟨i,hi,hn⟩ := not_subset.mp h
    simp only [power,Finsupp.prod]
    apply prod_eq_zero hi
    simp [keep,hn,zero_pow (Finsupp.mem_support_iff.mp hi)]

theorem same {c : (α →₀ ℕ) → ℂ} (s : Summable (fun i => ‖c i‖))
    {f : (α → ℂ) → ℂ}
    (sum : ∀ u, (∀ i, ‖u i‖ ≤ 1) → HasSum (fun m => power u m * c m) (f u))
    {S T : Finset α} (equal : ∀ u, (∀ i, ‖u i‖ = 1) → f (keep S u) = f (keep T u))
    (m : α →₀ ℕ) (hit : m.support ⊆ S) (miss : ¬m.support ⊆ T) : c m = 0 := by
  let d (F : Finset α) (j : α →₀ ℕ) := if j.support ⊆ F then c j else 0
  have b (F : Finset α) (j : α →₀ ℕ) : ‖d F j‖ ≤ ‖c j‖ := by
    unfold d
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have abs : Summable (fun j => ‖d S j - d T j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => (norm_sub_le _ _).trans (add_le_add (b S j) (b T j))) (s.add s)
  have h : Vanishes (fun j => d S j - d T j) := by
    intro u hu
    have e := (sum _ (disk S u hu)).sub (sum _ (disk T u hu))
    rw [equal u hu,sub_self] at e
    apply e.congr_fun
    intro j
    simp only [project,d,mul_sub,ite_mul,mul_ite,mul_zero,zero_mul]
  simpa [d,hit,miss] using unique h abs m

end
end YMCS.Isolation
