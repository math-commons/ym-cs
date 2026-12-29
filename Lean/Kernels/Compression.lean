import FaceEmbedding
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers

open YM.Next.Free (crossW)

variable {β τ μ D : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {h : Fits M n} {A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ}
    {R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ}

def Evaluates (h : Fits M n) (A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ)
    (B : Branch l M β τ F) : Prop :=
  ∀ k v, curl (Prediction.d _) (Axial.focus B k v) =
    curl (Prediction.d _) (down (bigger l h) (A *ᵥ up h (basis3 k v)))

def Priced (l : ℕ+) (R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ) (μ D : ℝ) : Prop :=
  ∀ x : Body 2 (n*l), (∑ y, crossW (ratio n l) μ x.1 y.1 * ‖R x y‖) ≤ D / (l.val:ℝ)^2

lemma increasing (B : Branch l M β τ F) (resp : Evaluates h A B)
    (link : d 1 (n*l) * A = R * d 1 n) (price : Priced l R μ D) (hm : 0 ≤ μ)
    (x : Site (fine l M)) (k i j : Axis) (e : i < j) :
    ∃ a : Face M → ℝ, diff (unrotated B) (((x,i),k),j) = ∑ z, a z • incidence z ∧
      carries (μ/3) l x feet a ≤ D * Ward.Path.ratio l * Ward.Path.ratio l := by
  let p : Fiber (bigger l h) x → ℝ := fun _ => (Fintype.card (Fiber (bigger l h) x) : ℝ)⁻¹
  let T := fun X : Fiber (bigger l h) x => R (X.val, plane i j e)
  let J := embedFace h k
  let a := FaceProjection.compress p T J
  refine ⟨a,?_,?_⟩
  · funext v
    rw [focus_apply,resp k v,curl_down _ _ _ _ _ e,Complex.ofReal_re]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [FaceProjection.evaluate p T J (fun z => incidence z v)]
    have eq : d 1 (n*l) *ᵥ (A *ᵥ up h (basis3 k v)) =
        R *ᵥ (d 1 n *ᵥ up h (basis3 k v)) := by rw [mulVec_mulVec,link,← mulVec_mulVec]
    rw [eq,reduce,avg,mul_sum]
    apply sum_congr rfl
    intro X _
    simp only [T,J,testBasis]
    rfl
  · let w := fun z : Face M => Powers.penalty (μ/3) l x (feet z)
    let W := fun (X : Fiber (bigger l h) x) (Y : Body 2 n) => crossW (ratio n l) μ X.val Y.1
    have mass : ∑ X, p X = 1 := by
      simp only [p,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀
        (show (Fintype.card (Fiber (bigger l h) x):ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]
    have wb (X : Fiber (bigger l h) x) (y : Body 2 n) :
        ∑ z, w z * ‖J y z‖ ≤ W X y := by
      have b := priceFace h l k X.val y hm
      rw [X.property] at b; exact b
    have q := FaceProjection.price p T J w W (D/(l.val:ℝ)^2) (fun _ => (Real.exp_pos _).le)
      (by intro; unfold p; positivity) mass wb (fun X => price (X.val,plane i j e))
    rw [show D * Ward.Path.ratio l * Ward.Path.ratio l = D/(l.val:ℝ)^2 by
      unfold Ward.Path.ratio; ring]
    refine le_trans (le_of_eq ?_) q
    refine sum_congr rfl fun z _ => ?_
    rw [Real.norm_eq_abs,mul_comm]

lemma to_extension (B : Branch l M β τ F) (resp : Evaluates h A B)
    (link : d 1 (n*l) * A = R * d 1 n) (price : Priced l R μ D) (hm : 0 ≤ μ) (hd : 0 ≤ D) :
    Extension B (μ/3) D := by
  rintro ⟨⟨⟨x,i⟩,k⟩,j⟩
  rcases lt_trichotomy i j with e | e | e
  · exact increasing B resp link price hm x k i j e
  · subst j
    refine ⟨0,?_,?_⟩
    · funext v
      rw [focus_apply]
      simp [curl]
    · simp only [carries,Pi.zero_apply,abs_zero,zero_mul,sum_const_zero]
      exact mul_nonneg (mul_nonneg hd (Ward.Path.ratio_pos l).le) (Ward.Path.ratio_pos l).le
  · obtain ⟨a,da,pa⟩ := increasing B resp link price hm x k j i e
    refine ⟨-a,?_,?_⟩
    · simp only [Pi.neg_apply,neg_smul,sum_neg_distrib,← da]
      funext v
      rw [Pi.neg_apply,focus_apply,focus_apply]
      simp only [curl,Complex.sub_re,Complex.add_re]; ring
    · simpa only [carries,Pi.neg_apply,abs_neg,feet,AnalyticHistory.tail] using pa

end YMCS.Descent
