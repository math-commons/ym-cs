import WholeTrace
import Singlet
import Mathlib.Tactic.Module

/-!
# The Wilson slice at every bare mass at least minus one
-/

namespace YMCS.LatticeTrace
open WilsonSlice GaugeTime Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] (X Y : Mat I) (m : ℝ)

def laplace (U : Mat I) := (1-U)ᴴ * (1-U)

def spatial := (3+m) • (1 : Mat I) - (1/2:ℝ) • (X+Xᴴ+Y+Yᴴ)

theorem laplace_form (h : Xᴴ * X = 1) :
    laplace X = (2:ℝ) • (1 : Mat I) - (X + Xᴴ) := by
  rw [laplace,conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    h,Matrix.mul_one,two_smul]
  abel

theorem positive (hx : Xᴴ * X = 1) (hy : Yᴴ * Y = 1) (hm : -1 ≤ m) :
    (spatial X Y m).PosSemidef := by
  have e : spatial X Y m =
      (1+m) • (1 : Mat I) + (1/2:ℝ) • (laplace X + laplace Y) := by
    rw [laplace_form _ hx,laplace_form _ hy,spatial]
    module
  rw [e]
  apply PosSemidef.add
  · exact PosSemidef.one.smul (by linarith : (0:ℝ) ≤ 1 + m)
  · exact ((posSemidef_conjTranspose_mul_self _).add
      (posSemidef_conjTranspose_mul_self _)).smul (by norm_num : (0:ℝ) ≤ 1/2)

variable {S : Type*} [Fintype S] [DecidableEq S] (U : S → Mat (Fin 2))

theorem temporal (h : ∀ x, (U x).det = 1 ∧ (U x)ᴴ * U x = 1 ∧ U x * (U x)ᴴ = 1) :
    (blockDiagonal U).det = 1 ∧ (blockDiagonal U)ᴴ * blockDiagonal U = 1 ∧
      blockDiagonal U * (blockDiagonal U)ᴴ = 1 := by
  rw [det_blockDiagonal,blockDiagonal_conjTranspose,← blockDiagonal_mul,← blockDiagonal_mul,
    funext (fun x => (h x).2.1),funext (fun x => (h x).2.2)]
  exact ⟨Finset.prod_eq_one (fun x _ => (h x).1),blockDiagonal_one,blockDiagonal_one⟩

variable {n : ℕ} (A D C : Fin (n+1) → Mat (Fin 2 × S))
  (V : Fin (n+1) → S → Mat (Fin 2))

theorem full_trace (hm : -1 ≤ m)
    (hx : ∀ t, (A t)ᴴ * A t = 1) (hy : ∀ t, (D t)ᴴ * D t = 1)
    (hv : ∀ t x, (V t x).det = 1 ∧ (V t x)ᴴ * V t x = 1 ∧ V t x * (V t x)ᴴ = 1) :
    let B t := spatial (A t) (D t) m
    let W t := blockDiagonal (V t)
    (dirac B C W).det = WholeTrace.value B C W ∧
    ∀ t k, (SliceWeight.weight k (top (C t)) (bottom _) (B t)).PosSemidef := by
  have he : Even (Fintype.card (Fin 2 × S)) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact even_two.mul_right _
  have b (t) := positive _ _ m (hx t) (hy t) hm
  have p (t) := temporal (V t) (hv t)
  exact ⟨WholeTrace.identity _ _ _ he (fun t => (p t).1) (fun t => (p t).2.1)
      (fun t => (p t).2.2) b,
    fun t k => SliceWeight.nonnegative k _ _ _ (b t)⟩

end
end YMCS.LatticeTrace
