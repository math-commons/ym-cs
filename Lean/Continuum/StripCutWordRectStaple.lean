import StripCutWordRectScale
/-! Spatial staple paths of arbitrary transverse length in either direction. Their endpoints remain those of the original link. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Rectangle
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open scoped Classical
variable {N : Shape} {A B : ℕ} {g : ℝ} {k : ℤ}

def across (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

def start (x : Base N) (i : Fin 2) (d : ℕ) : Base N := x - advance i d (0,0)

lemma advance_add (x y : Base N) (i : Fin 2) (n : ℕ) :
    advance i n (x+y) = x + advance i n y := by
  induction n with
  | zero => rfl
  | succ n h =>
    have u (t : Base N) : advance i (n+1) t = Plane.δ i (advance i n t) :=
      Function.iterate_succ_apply' _ _ _
    rw [u,u,h]
    fin_cases i <;> apply Prod.ext <;> simp [Plane.δ,add_assoc]

lemma advance_start (x : Base N) (i : Fin 2) (n : ℕ) : advance i n (start x i n) = x := by
  have h := advance_add (start x i n) (0,0) i n
  change advance i n (start x i n + 0) = _ at h
  rw [add_zero] at h
  exact h.trans (sub_add_cancel _ _)

def offsite (x : Base N) (i : Fin 2) (d : ℕ) (forward : Bool) :=
  if forward then advance i d x else start x i d

def leg (X : Links N) (x : Base N) (i : Fin 2) (d : ℕ) (forward : Bool) :=
  if forward then walk X i x d else (walk X i (start x i d) d)⁻¹

lemma leg_gauge (X : Links N) (G : Line N) (x : Base N) (i : Fin 2) (d : ℕ) (f : Bool) :
    leg (Bridge.rotate src dst G X) x i d f =
      G x * leg X x i d f * (G (offsite x i d f))⁻¹ := by
  cases f <;> simp [leg,offsite,walk_gauge,advance_start,mul_assoc]

lemma offsite_comm (x : Base N) (i : Fin 2) (d : ℕ) (f : Bool) :
    Plane.δ i (offsite x (across i) d f) = offsite (Plane.δ i x) (across i) d f := by
  have a : Plane.δ i x = Plane.δ i (0 : Base N) + x := by
    fin_cases i <;> apply Prod.ext <;> simp [Plane.δ,add_comm]
  rw [a]
  have b (y : Base N) : Plane.δ i y = Plane.δ i (0 : Base N) + y := by
    fin_cases i <;> apply Prod.ext <;> simp [Plane.δ,add_comm]
  rw [b (offsite _ _ _ _)]
  cases f
  · simp only [offsite,start,Bool.false_eq_true,if_false]
    abel
  simp only [offsite,if_true,advance_add]

end Rectangle

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
