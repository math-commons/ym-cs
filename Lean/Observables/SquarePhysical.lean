import SquareFraction

/-!
# One-square certificates on the original signed regulator and positive matrices
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}

open Strip.Cutoff Integrated

theorem signed_square_rate (j : 0 < S) (c : 0 < R) (s : SquareTest 1 l S R) :
    Certified l (log (64/63)/R) := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  rw [show log (64/63)/R = squareRate R (1/14) by unfold squareRate; norm_num]
  exact certify_purity a c (by norm_num) le_rfl
    ((by norm_num : (1:ℝ)-1/14 ≤ 13/14).trans (s.lower one_pos a c j))

theorem two_cubes_rate (j : 0 < S) (c : 0 < R) (s : TwoCubes 1 l S R) :
    Certified l (log (12800/441)/R) := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have f := ge_of_tendsto_of_frequently (raw_double_limit one_pos a c j) s
  have v : (2:ℝ) ∈ Set.Icc 1 2 := by norm_num
  rw [show log (12800/441)/R = squareRate R (1/400) by unfold squareRate; norm_num]
  exact certify_purity a c (by norm_num) (by norm_num)
    ((by norm_num : (1:ℝ)-1/400 ≤ 399/400).trans (f.trans
      (exp_le_exp.mpr (double_density (unpriced one_pos a c) v v))))

theorem actual_square_rate (l : ℕ) :
    ∃ β : ℕ → ℝ, (∀ i, 0 < β i) ∧ Tendsto β atTop (𝓝[>] 0) ∧
      (∀ R, Nonempty (Tower β (truePrice β 1 l) 1 l R 2 2)) ∧
      ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ 1/14 →
      (OnShape β (truePrice β 1 l) 1 l R 2 2 ε ∨
        BandShape β (truePrice β 1 l) 1 l R 1 2 2 1 (ε/2)) →
      Certified l (squareRate R ε) := by
  obtain ⟨P,β,h,_,j,e,a,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨β,j,e,fun R => t R 2 2,fun R ε c p u v => certify_purity h c p u ?_⟩
  have f := unpriced one_pos h c
  have b : (0:ℝ) < 2 := by norm_num
  rcases v with w|w
  · exact w.lower a j e c b b f
  have q := band_purity a j e c f w (by linarith)
  rw [Nat.cast_one,one_mul] at q
  nlinarith only [q,sq_nonneg ε]

theorem actual_copies (l : ℕ) (p : 0 < d) :
    ∃ (P : Period → ℝ) (β : ℕ → ℝ), Candidate 1 l P ∧
      (∀ i, 0 < β i) ∧ Tendsto β atTop (𝓝[>] 0) ∧
      (∀ R, Nonempty (Tower β (truePrice β 1 l) 1 l R 2 2)) ∧
      (Copies (Stress.rect (relative P 1)) d →
        ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ 1/14 →
        BandShape β (truePrice β 1 l) 1 l R 1 2 2 d (ε/2) → Ranked l d (squareRate R ε)) := by
  obtain ⟨P,β,h,_,j,e,a,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨P,β,h,j,e,fun R => t R 2 2,fun b R ε c v u w =>
    copies_gap h p b c v u ?_⟩
  exact le_trans (by nlinarith only [sq_nonneg ε])
    (band_purity a j e c (unpriced one_pos h c) w (by linarith))

#print axioms signed_square_rate
#print axioms two_cubes_rate
#print axioms actual_square_rate
#print axioms actual_copies

end YMCS.Five.Exterior.Slab
