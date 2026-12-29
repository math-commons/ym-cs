import Occurrence
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Allocating the actual log by distinct high positions

The logarithms of the ratios over a Boolean cube form a closed
one-form. Their sums over each possible support give a primitive
which divides each piece equally among its incident positions.
-/

namespace YMCS.RootSplit
open Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

def zeta (g : Finset ι → ℂ) (A : Finset ι) := ∑ T ∈ A.powerset, g T
def cut (x : ι) (g : Finset ι → ℂ) (T : Finset ι) := if x ∈ T then g T else 0
def delta (Z : Finset ι → ℂ) (x : ι) (A : Finset ι) :=
  Complex.log (Z A / Z (A.erase x))

theorem invert {f g : Finset ι → ℂ} (h : ∀ A, zeta f A = zeta g A) (A : Finset ι) :
    f A = g A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have e : ∑ T ∈ A.powerset.erase A, f T = ∑ T ∈ A.powerset.erase A, g T := by
      apply sum_congr rfl
      intro T hT
      obtain ⟨ne,sub⟩ := mem_erase.mp hT
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub,ne⟩)
    have ha : A ∈ A.powerset := mem_powerset.mpr (Subset.refl A)
    rw [sum_erase_eq_sub ha,sum_erase_eq_sub ha,← zeta,← zeta,h] at e
    exact sub_right_inj.mp e

theorem strip (g : Finset ι → ℂ) (x : ι) (A : Finset ι) :
    zeta (cut x g) A = zeta g A - zeta g (A.erase x) := by
  have s : (A.erase x).powerset = A.powerset.filter fun T => x ∉ T := by
    ext T
    simp only [mem_powerset,mem_filter,subset_erase]
  unfold zeta
  rw [s,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  by_cases h : x ∈ T <;> simp [cut,h]

theorem branch {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    Complex.log (Complex.exp (a - b)) = a - b := by
  have e := (Complex.abs_im_le_norm (a-b)).trans (norm_sub_le a b)
  have r := abs_le.mp e
  exact Complex.log_exp (by linarith [r.1,Real.pi_gt_three])
    (by linarith [r.2,Real.pi_gt_three])

structure Data (Z : Finset ι → ℂ) (g : ι → Finset ι → ℂ) : Prop where
  empty : Z ∅ = 1
  nz : ∀ A, Z A ≠ 0
  localSum : ∀ x A, zeta (g x) A = delta Z x A
  price : ∀ x A, ‖delta Z x A‖ ≤ 1

variable {Z : Finset ι → ℂ} {g : ι → Finset ι → ℂ} (H : Data Z g)
include H

theorem square (x y : ι) (A : Finset ι) :
    delta Z x A - delta Z x (A.erase y) =
      delta Z y A - delta Z y (A.erase x) := by
  have eq (z : ι) (B : Finset ι) : Complex.exp (delta Z z B) = Z B / Z (B.erase z) :=
    Complex.exp_log (div_ne_zero (H.nz _) (H.nz _))
  have er : (A.erase x).erase y = (A.erase y).erase x := by
    ext
    simp only [mem_erase]
    tauto
  rw [← branch (H.price x A) (H.price x (A.erase y)),
    ← branch (H.price y A) (H.price y (A.erase x)),Complex.exp_sub,Complex.exp_sub,
    eq,eq,eq,eq,er,div_div_eq_mul_div,div_div_eq_mul_div]
  ring_nf

theorem agree (x y : ι) (T : Finset ι) :
    cut y (g x) T = cut x (g y) T := by
  apply invert _ T
  intro A
  rw [strip,strip,H.localSum,H.localSum,H.localSum,H.localSum,square H]

theorem incident (x : ι) (T : Finset ι) (h : x ∉ T) : g x T = 0 := by
  have e : g x T = cut x (g x) T := by
    apply invert _ T
    intro A
    rw [strip,H.localSum,H.localSum,delta,delta,erase_idem,
      div_self (H.nz _),Complex.log_one,sub_zero]
  simpa [cut,h] using e

variable [Fintype ι]

def common (g : ι → Finset ι → ℂ) (T : Finset ι) :=
  ∑ x, g x T / T.card

def part (g : ι → Finset ι → ℂ) (x : ι) :=
  zeta (fun T => g x T / T.card) univ

theorem recover (x : ι) (T : Finset ι) : cut x (common g) T = g x T := by
  by_cases h : x ∈ T
  · rw [cut,if_pos h,common]
    have eq : ∑ y, g y T / (T.card:ℂ) = ∑ _y ∈ T, g x T / (T.card:ℂ) := by
      rw [← sum_subset (subset_univ T) (f := fun y => g y T / (T.card:ℂ))
        (fun y _ hn => by rw [incident H y T hn,zero_div])]
      apply sum_congr rfl
      intro y hy
      have e := agree H y x T
      simp only [cut,if_pos h,if_pos hy] at e
      rw [e]
    rw [eq,sum_const,nsmul_eq_mul]
    have nz : (T.card:ℂ) ≠ 0 := by exact_mod_cast (card_ne_zero.mpr ⟨x,h⟩)
    field_simp
  rw [cut,if_neg h,incident H x T h]

theorem primitive (A : Finset ι) : Complex.exp (zeta (common g) A) = Z A := by
  induction A using Finset.induction_on with
  | empty =>
    rw [H.empty]
    simp [zeta,common]
  | @insert x s h ih =>
    have e := strip (common g) x (insert x s)
    rw [erase_insert h,show (cut x (common g)) = g x from funext (recover H x),
      H.localSum,delta,erase_insert h] at e
    rw [eq_add_of_sub_eq' e.symm,Complex.exp_add,ih,
      Complex.exp_log (div_ne_zero (H.nz _) (H.nz _))]
    exact mul_div_cancel₀ _ (H.nz _)

theorem allocate : Complex.exp (∑ x, part g x) = Z univ := by
  unfold part zeta
  rw [sum_comm]
  exact primitive H _

theorem invariant {W : Finset ι → ℂ} {f : ι → Finset ι → ℂ} (K : Data W f)
    (x : ι) (same : ∀ A, Z A / Z (A.erase x) = W A / W (A.erase x)) :
    part g x = part f x := by
  have eq : g x = f x := by
    refine funext (invert ?_)
    intro A
    rw [H.localSum,K.localSum,delta,delta,same]
  simp only [part,eq]

end
end YMCS.RootSplit
