import FirstOffset

/-!
# Compression of the free first-difference matrix with its inverse cube bound
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.First
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YM.Next.Free (crossW motion motion_walk motion_zero knock_entry)
variable {β τ μ D : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {h : Fits M n} {A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ}
    {R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ}


def PricedFirst (l : ℕ+) (R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ) (μ D : ℝ) : Prop :=
  ∀ x : Body 2 (n*l), (∑ y, crossW (ratio n l) μ x.1 y.1 * ‖R x y‖) ≤ D / (l.val:ℝ)^3

def FirstAction (A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ)
    (R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ) (u : Axis) :=
  motion (TypeFace 2) (n*l) [u.succ] * (d 1 (n*l) * A) =
    R * (motion (TypeFace 2) n [u.succ] * d 1 n)

def measured (B : Branch l M β τ F) (u : Axis) (x : Face (fine l M)) :=
  diff (unrotated B) (shiftFace u x) - diff (unrotated B) x

lemma increasing_first (B : Branch l M β τ F) (resp : Evaluates h A B)
    (u : Axis) (link : FirstAction A R u) (price : PricedFirst l R μ D) (hm : 0 ≤ μ)
    (x : Site (fine l M)) (k i j : Axis) (e : i < j) :
    ∃ a : Face M → ℝ, measured B u (((x,i),k),j) = ∑ z, a z • rising u z ∧
      carries (μ/3) l x feet a ≤ D / (l.val:ℝ)^3 := by
  let p : Fiber (bigger l h) x → ℝ := fun _ => (Fintype.card (Fiber (bigger l h) x) : ℝ)⁻¹
  let T := fun X : Fiber (bigger l h) x => R (X.val, plane i j e)
  let J := embedFace h k
  let a := FaceProjection.compress p T J
  refine ⟨a,?_,?_⟩
  · funext v
    simp only [measured,shiftFace,feet,AnalyticHistory.tail,Pi.sub_apply,focus_apply,
      resp k v,curl_down _ _ _ _ _ e,Complex.ofReal_re,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [FaceProjection.evaluate p T J (fun z => rising u z v),first_down]
    have eq : motion (TypeFace 2) (n*l) [u.succ] *ᵥ (d 1 (n*l) *ᵥ (A *ᵥ up h (basis3 k v))) =
        R *ᵥ (motion (TypeFace 2) n [u.succ] *ᵥ (d 1 n *ᵥ up h (basis3 k v))) := by
      unfold FirstAction at link
      simp only [mulVec_mulVec,link]
    rw [eq,reduce,avg,mul_sum]
    apply sum_congr rfl
    intro X _
    simp only [T,J,first_basis]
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
    have q := FaceProjection.price p T J w W (D/(l.val:ℝ)^3) (fun _ => (Real.exp_pos _).le)
      (by intro; unfold p; positivity) mass wb (fun X => price (X.val,plane i j e))
    refine le_trans (le_of_eq ?_) q
    refine sum_congr rfl fun z _ => ?_
    rw [Real.norm_eq_abs,mul_comm]

#print axioms increasing_first

end YMCS.Descent.First
