import FourthLow

/-!
# The four-thirds estimate on the physical square and the two cubes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Fourth
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l d : ℕ} {S : ℝ}
variable {a b c e u₀ v₀ : ℝ}

open Strip.Cutoff Integrated

theorem Path.certify (w : Path x n y) (a : Candidate 1 l P) (c : 0 < R)
    (d : 1-x ≤ purity (box P R) 2 2) : Certified l (rate R n y) := by
  obtain ⟨b,f⟩ := Stress.relative_data a
  exact (w.start b.trace c (by rw [price_defect];linarith only [d])).certify b f

theorem Path.copies (w : Path x n y) (a : Candidate 1 l P) (p : 0 < d)
    (h : Copies (Stress.rect (relative P 1)) d) (c : 0 < R)
    (j : 1-x ≤ (d:ℝ) * purity (box P R) 2 2) : Ranked l d (rate R n y) := by
  obtain ⟨b,f⟩ := Stress.relative_data a
  have q := h.trace p b.trace
  have e := w.start q c (by rw [reduced_defect _ p,price_defect,sub_sub_cancel];linarith only [j])
  exact certify_rank f p e.rate (fun _ v t => restore_full p (e.fast q v t))

theorem Path.square (w : Path x n y) (j : 0 < S) (c : 0 < R)
    (b : ∃ᶠ o in shapeFilter S R (2,2), 1-x ≤ rawMoment 1 (l:ℤ) o 2) :
    Certified l (rate R n y) := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact w.certify a c (ge_of_tendsto_of_frequently (square_limit one_pos a c j) b)

theorem Path.cubes (w : Path x n y) (j : 0 < S) (c : 0 < R)
    (b : ∃ᶠ o in base S R, 1-x ≤ rawDouble 1 (l:ℤ) o) :
    Certified l (rate R n y) := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have f := ge_of_tendsto_of_frequently (raw_double_limit one_pos a c j) b
  have v : (2:ℝ) ∈ Set.Icc 1 2 := by norm_num
  exact w.certify a c (f.trans (exp_le_exp.mpr (double_density (unpriced one_pos a c) v v)))

theorem Path.cut (w : Path x n y) (j : 0 < S) (c : 0 < R)
    (b : PureShape l S R 2 2 x) : Certified l (rate R n y) := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact w.certify a c (b.lower a j c (by norm_num) (by norm_num))

#print axioms Path.certify
#print axioms Path.copies
#print axioms Path.square
#print axioms Path.cubes
#print axioms Path.cut

end YMCS.Five.Exterior.Slab.Fourth
