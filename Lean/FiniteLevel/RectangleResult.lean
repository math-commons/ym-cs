import RectangleFine
import RectangleQuick
/-!
# Signed rectangle and two-cube tests, with separate multiplicity hypothesis for higher rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}
open Strip.Cutoff Integrated

def rate (R y : ℝ) := Fourth.rate (R*y) 21 (26757238836/10^30)

theorem Test.start (w : Test x y) (h : Trace F) (c : 0 < R) (b : Slab.defect F R ≤ x) :
    SquareAt F ((4/3)^21*(R*y)) (rate R y) :=
  Fourth.at_1_10.start h (mul_pos c w.pos) (w.run h c b)

theorem Test.mass (w : Test x y) (c : 0 < R) (k : y ≤ z) :
    1 / (10*z*R) < rate R y := by
  have o := w.pos
  have l := o.trans_le k
  refine lt_of_le_of_lt ?_ (Fourth.tenth (mul_pos c o))
  field_simp
  exact k

theorem Test.certify (w : Test x y) (a : Candidate 1 l P) (c : 0 < R)
    (d : 1-x ≤ purity (box P R) 2 2) : Certified l (rate R y) := by
  obtain ⟨b,f⟩ := Stress.relative_data a
  exact (w.start b.trace c (by rw [price_defect];linarith only [d])).certify b f

theorem Test.copies (w : Test x y) (a : Candidate 1 l P) (p : 0 < d)
    (h : Copies (Stress.rect (relative P 1)) d) (c : 0 < R)
    (j : 1-x ≤ (d:ℝ) * purity (box P R) 2 2) : Ranked l d (rate R y) := by
  obtain ⟨b,f⟩ := Stress.relative_data a
  have q := h.trace p b.trace
  have e := w.start q c (by rw [reduced_defect _ p,price_defect,sub_sub_cancel];linarith only [j])
  exact certify_rank f p e.rate (fun _ v t => restore_full p (e.fast q v t))

def Input (l : ℕ) (S R r : ℝ) :=
    (∃ᶠ o in shapeFilter S R (2,2), r ≤ rawMoment 1 (l:ℤ) o 2) ∨
    (∃ᶠ o in base S R, r ≤ rawDouble 1 (l:ℤ) o) ∨ PureShape l S R 2 2 (1-r)

theorem Test.apply (w : Test x y) (j : 0 < S) (c : 0 < R)
    (p : 1-x ≤ r) (b : Input l S R r) : Certified l (rate R y) := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  apply w.certify a c
  refine p.trans ?_
  rcases b with b|b|b
  · exact ge_of_tendsto_of_frequently (square_limit one_pos a c j) b
  · have f := ge_of_tendsto_of_frequently (raw_double_limit one_pos a c j) b
    have v : (2:ℝ) ∈ Set.Icc 1 2 := by norm_num
    exact f.trans (exp_le_exp.mpr (double_density (unpriced one_pos a c) v v))
  simpa only [sub_sub_cancel] using b.lower a j c (by norm_num) (by norm_num)

#print axioms Test.start
#print axioms Test.mass
#print axioms Test.certify
#print axioms Test.copies
#print axioms Test.apply
end YMCS.Marked.FiniteLevel.Rectangle
