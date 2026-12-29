import StripPath
import UncutInputs
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

namespace Coupling
variable {x : Site M} {y : Site N} {U : Field M} {V : Field N} {g : Test N}

lemma original_law (h : ForwardHistory l τ r ρ k n B W X Y) :
    W = Laws.start N (B*(l.val:ℝ)^n) k := by
  induction h with
  | bare => rw [pow_zero,mul_one]
  | @next n N M B s W I J prev Q hs e _ ih =>
    rw [pow_succ,show B*((l.val:ℝ)^n*l.val) = l.val*B*l.val^n by ring]
    exact ih

lemma original_size (h : ForwardHistory l τ r ρ k n B W X Y) (i : Axis) :
    (N i).val = l.val^n*(M i).val := by
  induction h with
  | bare => rw [pow_zero,one_mul]
  | next _ _ _ _ _ ih =>
    rw [ih,pow_succ,mul_assoc]
    rfl

variable {a m : ℕ}

def Half (a : ℕ) (M : Shape) := ∀ i, (M i).val = if i = 0 then a else 2*a
def Full (a : ℕ) (M : Shape) := ∀ i, (M i).val = 2*a

lemma full_start (h : ForwardHistory l τ r ρ k n B W X Y) (a : Full m M) :
    Full (l.val^n*m) N := by
  intro i
  rw [original_size h,a i,mul_left_comm]

lemma half_start (h : ForwardHistory l τ r ρ k n B W X Y) (a : Half m M) :
    Half (l.val^n*m) N := by
  intro i
  rw [original_size h,a i]
  split
  · rfl
  · rw [mul_left_comm]

lemma tall_start (h : ForwardHistory l τ r ρ k n B W X Y) (a : Tall (2*m) M) :
    Tall (2*(l.val^n*m)) N := by
  intro i
  rw [original_size h,mul_left_comm]
  exact Nat.mul_le_mul_left _ (a i)

def Disperse (k : ℤ) (B : ℝ) (a : ℕ) :=
  ∀ (N D H : Shape), Tall (2*a) N → Full a D → Half a H →
  ∀ {x : Site N} {y : Site D} {m : ℕ} {f : Test N} {g : Test D},
    2*(m+2) ≤ a → Twin x y m f g →
    let W := Laws.start N B k
    let A := Laws.start D B k
    let J := Laws.start H B k
    Tested J.zE A.zE (f.pure W / W.zE) (g.pure A / A.zE) ∧
    Tested J.zP A.zP (f.doubled W / W.zP) (g.doubled A / A.zP)

lemma cell_margin (l : ℕ+) (n : ℕ) (p : 58 ≤ m) : 2*(l.val^n*27+2) ≤ l.val^n*m := by
  have : 0 < l.val^n := by positivity
  have := Nat.mul_le_mul_left (l.val^n) p
  omega

end Coupling

end
end YMCS.Torus.Vacuum.Forest
