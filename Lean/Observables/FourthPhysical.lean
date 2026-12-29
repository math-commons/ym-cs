import FourthSigned

/-!
# A single-rank physical threshold of 0.898242 and its integrated versions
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

theorem one_scale (j : 0 < S) (c : 0 < R)
    (b : (∃ᶠ o in shapeFilter S R (2,2), 898242/1000000 ≤ rawMoment 1 (l:ℤ) o 2) ∨
      (∃ᶠ o in base S R, 898242/1000000 ≤ rawDouble 1 (l:ℤ) o) ∨
      PureShape l S R 2 2 (101758/1000000)) :
    Certified l (rate R 42 (104160611469/10^30)) := by
  rcases b with b|b|b
  · exact at_101758_1000000.square j c (by norm_num at b ⊢;exact b)
  · exact at_101758_1000000.cubes j c (by norm_num at b ⊢;exact b)
  exact at_101758_1000000.cut j c b

theorem panels (l : ℕ) :
    ∃ β : ℕ → ℝ, (∀ i, 0 < β i) ∧ Tendsto β atTop (𝓝[>] 0) ∧
      (∀ R, Nonempty (Tower β (truePrice β 1 l) 1 l R 2 2)) ∧
      ∀ (R x y : ℝ) (n : ℕ), 0 < R → 0 < x → x ≤ 1 → Path x n y →
      (OnShape β (truePrice β 1 l) 1 l R 2 2 x ∨
        BandShape β (truePrice β 1 l) 1 l R 1 2 2 1 (x/2)) →
      Certified l (rate R n y) := by
  obtain ⟨P,β,h,_,j,e,a,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨β,j,e,fun R => t R 2 2,fun R x y n c _ u w v => w.certify h c ?_⟩
  have f := unpriced one_pos h c
  have b : (0:ℝ) < 2 := by norm_num
  rcases v with g|g
  · exact g.lower a j e c b b f
  have q := band_purity a j e c f g (by linarith)
  rw [Nat.cast_one,one_mul] at q
  nlinarith only [q,sq_nonneg x]

theorem repeated (l : ℕ) (p : 0 < d) :
    ∃ (P : Period → ℝ) (β : ℕ → ℝ), Candidate 1 l P ∧
      (∀ i, 0 < β i) ∧ Tendsto β atTop (𝓝[>] 0) ∧
      (∀ R, Nonempty (Tower β (truePrice β 1 l) 1 l R 2 2)) ∧
      (Copies (Stress.rect (relative P 1)) d →
        ∀ (R x y : ℝ) (n : ℕ), 0 < R → 0 < x → x ≤ 1 → Path x n y →
        BandShape β (truePrice β 1 l) 1 l R 1 2 2 d (x/2) → Ranked l d (rate R n y)) := by
  obtain ⟨P,β,h,_,j,e,a,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨P,β,h,j,e,fun R => t R 2 2,fun b R x y n c _ u w v =>
    w.copies h p b c ?_⟩
  exact le_trans (by nlinarith only [sq_nonneg x])
    (band_purity a j e c (unpriced one_pos h c) v (by linarith))

#print axioms one_scale
#print axioms panels
#print axioms repeated

end YMCS.Five.Exterior.Slab.Fourth
