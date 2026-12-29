import RepeatSeam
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

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

def Short (n : ℕ) (z : Offset) := ∀ i, |z i| ≤ (n:ℤ)
variable {z : Offset}

lemma Short.inc (h : Short n z) (i : Axis) : Short (n+1) (z+e i) := by
  intro j
  have := abs_le.mp (h j)
  apply abs_le.mpr
  by_cases a : j = i
  · subst j; simp only [e,Pi.add_apply,Pi.single_eq_same]; omega
  · simp only [e,Pi.add_apply,Pi.single_eq_of_ne a]; omega

lemma Short.dec (h : Short n z) (i : Axis) : Short (n+1) (z-e i) := by
  intro j
  have := abs_le.mp (h j)
  apply abs_le.mpr
  by_cases a : j = i
  · subst j; simp only [e,Pi.sub_apply,Pi.single_eq_same]; omega
  · simp only [e,Pi.sub_apply,Pi.single_eq_of_ne a]; omega

lemma no_winding (x : Site M) (a : Tall (n+1) M) (h : Short n z) :
    atOffset x z = x ↔ z = 0 := by
  constructor
  · intro u
    funext i
    have b : x i + (z i : ZMod (M i).val) = x i := congrFun u i
    have d := (CharP.intCast_eq_zero_iff (ZMod (M i).val) (M i).val (z i)).mp
      (add_eq_left.mp b)
    change z i = 0
    by_contra p
    have w := Int.le_of_dvd (abs_pos.mpr p) (show ((M i).val:ℤ) ∣ |z i| from
      by
        rcases le_total 0 (z i) with u|u
        · rwa [abs_of_nonneg u]
        · rwa [abs_of_nonpos u,dvd_neg])
    have := a i
    have := h i
    omega
  · rintro rfl; exact at_zero _

def Same (x : Site M) (y : Site N) (U : Field M) (V : Field N) :=
  ∀ z : Offset, ∀ i, U (atOffset x z,i) = V (atOffset y z,i)

def Related (x : Site M) (y : Site N) (n : ℕ) (v : State M → ℂ) (w : State N → ℂ) :=
  ∀ z : Offset, Short n z → ∀ c,
    turn x z * v (atOffset x z,c) = turn y z * w (atOffset y z,c)

lemma delta (x : Site M) (y : Site N) (a : Tall (n+1) M) (b : Tall (n+1) N)
    (c : Color × Spin) :
    Related x y n (Pi.single (x,c) (1:ℂ)) (Pi.single (y,c) (1:ℂ)) := by
  intro z p d
  by_cases h : z = 0
  · subst z
    simp [at_zero,turn_zero,Pi.single_apply]
  · have r : (atOffset x z,d) ≠ (x,c) := fun t => h ((no_winding x a p).mp (Prod.mk.inj t).1)
    have s : (atOffset y z,d) ≠ (y,c) := fun t => h ((no_winding y b p).mp (Prod.mk.inj t).1)
    simp [Pi.single_eq_of_ne r,Pi.single_eq_of_ne s]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
