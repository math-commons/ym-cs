import TileEdge
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open YMCS.TreeQuotient (segment rev)
variable {F : Field M} {i j : Axis} {x : Site M} {n m : ℕ}
open Schur.Estimate YMCS.TreeQuotient.Wave
variable {G : Field (fine k M)} {e : Site M × Axis} {w : Seeds k}
variable {U : Field M}


def loopIncrement (U : Field M) (G : Field (fine k M)) (x : Site M) (i j c : Axis) :=
  increment U G (x,i) c + increment U G (step x i,j) c +
    -increment U G (step x j,i) c + -increment U G (x,j) c

variable (e₁ : EdgeControl U G (x,i) c a r)
  (e₂ : EdgeControl U G (step x i,j) c a r)
  (e₃ : EdgeControl U G (step x j,i) c a r)
  (e₄ : EdgeControl U G (x,j) c a r)
include e₁ e₂ e₃ e₄

lemma face_sample (w : Seeds k) :
    |sinPart (face U x i j) c - sinPart (face (oneSample G w) x i j) c -
      loopIncrement U G x i j c w| ≤ 64*a*r := by
  have g := ((((e₁.compare w).times (e₂.compare w)).times
    (e₃.compare w).rev).times (e₄.compare w).rev).err
  exact g.trans_eq (by ring)

lemma face_average :
    |expectation (Seeds k) (loopIncrement U G x i j c) -
      curl i j (comp (mismatch U G) i c) (comp (mismatch U G) j c) x| ≤ 16*a*r := by
  have g := abs_le.mp e₁.avg
  have h := abs_le.mp e₂.avg
  have b := abs_le.mp e₃.avg
  have d₀ := abs_le.mp e₄.avg
  simp only [loopIncrement,map_add,map_neg,curl,diff,Pi.sub_apply,shift,comp]
  simp only [step,Prediction.d] at *
  rw [abs_le]
  constructor <;> linarith only [g,h,b,d₀]

theorem face_residual {f : Seeds k → ℝ}
    (y : ∀ w, |sinPart (face (oneSample G w) x i j) c - f w| ≤ 3*a*r) :
    |sinPart (face U x i j) c - expectation (Seeds k) f -
      curl i j (comp (mismatch U G) i c) (comp (mismatch U G) j c) x| ≤ 83*a*r := by
  let g := fun _ : Seeds k => sinPart (face U x i j) c
  let h := loopIncrement U G x i j c
  have p (w : Seeds k) : |(g - f - h) w| ≤ 67*a*r := by
    have b := abs_le.mp (face_sample e₁ e₂ e₃ e₄ w)
    have d₀ := abs_le.mp (y w)
    simp only [Pi.sub_apply,g,h,abs_le]
    constructor <;> linarith only [b,d₀]
  have z₁ := mean_le p
  unfold g h at z₁
  rw [map_sub,map_sub,constant_mean,abs_le] at z₁
  have z₂ := abs_le.mp (face_average e₁ e₂ e₃ e₄)
  rw [abs_le]
  constructor <;> linarith only [z₁,z₂]

end
end YMCS.Torus.Squares
