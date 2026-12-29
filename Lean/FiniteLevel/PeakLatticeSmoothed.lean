import PeakLatticeBianchi
/-!
# Covariant averaging and the residual of the actual bounded curvature field
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
def trial (U : Field M) (h : ℝ) (n : ℕ) :=
  Shift.test (direct U) (box (direct U) n) (dual U h)

def curlResidue (U : Field M) (h : ℝ) (n : ℕ) (W : Axis → Uniform M) (i j : Axis) :=
  let A := direct U
  let J := box A n
  curl h A (trial U h n) i j + A i (A j (J (J (curl h (backwards A) W i j))))

structure Width (U : Field M) (h t : ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  low : t ≤ n*h
  high : n*h ≤ 2*t
  size : ∀ i, ‖trial U h n i‖ ≤ 1
  bianchi : ‖Shift.div h (direct U) (trial U h n)‖ ≤ 84*t+6*h

theorem Cap.averaged (f : Cap U h) (hh : 0 < h) (ht : 0 < t)
    (small : t ≤ 1) (low : h ≤ t^3) (hq : 0 ≤ q) (hl : 0 ≤ l) :
    ∃ n, Width U h t n ∧ ∀ W : Axis → Uniform M,
      Spread (direct U) (dual U h) W q → (∀ i, ‖W i‖ ≤ l) →
      ∀ i j, ‖curlResidue U h n W i j‖ ≤ 4*h+2*(392*q+28*l)*t := by
  obtain ⟨n,b,m,hn,lo,hi,avg,b₀,_,price⟩ :=
    physical hh ht small low (by norm_num) zero_le_one hl hq (f.uniform hh)
  have cost : rate Axis 2 = 14 := by norm_num [rate,Axis]
  rw [cost] at b₀ price
  refine ⟨n,⟨hn,lo,hi,?_,?_⟩,?_⟩
  · intro i
    exact ((direct U i).norm_map _).trans_le (avg.twice_le (f.dual_le hh) i)
  · have z₀ := avg.div_error (f.dual_le hh)
    have z₁ := (avg.short _).trans ((avg.short _).trans (f.bianchi_le hh))
    have z₂ := (norm_sub_le _ _).trans (add_le_add z₀ z₁)
    rw [add_sub_cancel_right] at z₂
    refine z₂.trans ?_
    simp only [Axis,Fintype.card_fin,Nat.cast_ofNat]
    linarith only [b₀]
  intro W a hw i j
  have z₀ := a.test_error avg hh (by norm_num) (f.dual_le hh) hw i j (f.uniform hh i j)
  refine z₀.trans ?_
  unfold budget at price
  linarith only [price]

#print axioms Cap.averaged

end YMCS.Peak.Lattice
