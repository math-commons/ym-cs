import TileCoercive
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

lemma L_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ x, |f x| ≤ g x) :
    L f ≤ L g := by
  apply le_of_sq_le_sq _ (nn _)
  rw [square,square]
  refine sum_le_sum fun i _ => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

lemma L_smul {α : Type} [Fintype α] (f : α → ℝ) (p : 0 ≤ A) :
    L (A • f) = A * L f := by
  unfold L
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  rw [sqrt_mul (sq_nonneg _),sqrt_sq p]

lemma subgrid {α β : Type} [Fintype α] [Fintype β]
    (e : α → β) (h : Function.Injective e) (f : β → ℝ) (g : ∀ x, 0 ≤ f x) :
    ∑ i, f (e i) ≤ ∑ i, f i := by
  rw [← sum_image h.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => g i

/-- A sample has one translated fine plaquette per coarse site.
It can wrap arbitrarily many times. -/
def sample (U : Field M) (a : Site N → Site M) (i : Axis) :=
  fun x => √(defect (U (a x,i)))

lemma sampled (U : Field M) (a : Site N → Site M) (h : Function.Injective a)
    (i : Axis) : L (sample U a i) ≤ √(links U) := by
  unfold L sample
  simp_rw [sq_sqrt (db _)]
  refine sqrt_le_sqrt ((subgrid a h (fun x => defect (U (x,i))) (fun _ => db _)).trans ?_)
  exact sum_le_sum fun x _ => single_le_sum (f := fun j => defect (U (x,j)))
    (fun _ _ => db _) (mem_univ i)

variable [Fintype I]

def patch (U : Field M) (b : Site N → Site M) (v : I → Site M) (i : I → Axis) :=
  ∑ t, sample U (fun y => b y+v t) (i t)

lemma patch_L (U : Field M) (b : Site N → Site M) (h : Function.Injective b)
    (v : I → Site M) (i : I → Axis) :
    L (patch U b v i) ≤ Fintype.card I * √(links U) := by
  unfold patch
  refine (length_sum _ _).trans ?_
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun t _ => sampled _ _ (fun _ _ e => h (add_right_cancel e)) _

end
end YMCS.Torus.Squares
