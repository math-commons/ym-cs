import WilsonCube
/-!
# Actual Wilson ratios at fixed physical period in every sufficiently small cube
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}


theorem fixed_level (k : ℕ) :
    ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ (h : ℕ+) (r : ℝ), 0 < r ∧
      ∀ z : ℝ, 0 < z → z ≤ r → Setup l (cube h) h.val (10*h.val/z) k t θ := by
  obtain ⟨L,p⟩ := all_periods
  obtain ⟨n,u⟩ := exists_nat_gt (max 32 L)
  let l : ℕ+ := ⟨2*n+1,by omega⟩
  have odd : Odd l.val := ⟨n,rfl⟩
  have b : 32 ≤ l.val := by
    have y : (32:ℝ) < n := (le_max_left _ _).trans_lt u
    have v : 32 < n := by exact_mod_cast y
    dsimp [l]
    omega
  have c : L < l.val := by
    refine ((le_max_right _ _).trans_lt u).trans_le ?_
    exact_mod_cast (show n ≤ l.val by dsimp [l]; omega)
  obtain ⟨t,q,j,d⟩ := p l odd b c k
  exact ⟨l,odd,b,t,q,j,fun _ g e => d.cubic g e⟩

theorem physical_size (l : ℕ+) (h : ℕ+) {z : ℝ} (v : 0 < z) (n : ℕ) (i : Axis) :
    ((lattice l (cube h) n i).val:ℝ) / levelβ l (10*h.val/z) n = z := by
  rw [levelβ,lattice_length,cube_length]
  push_cast
  field_simp

theorem physical_side (d : 2 ≤ l.val) (h : ℕ+) {z : ℝ} (v : 0 < z) (p : 0 < s) :
    Tendsto (fun n => (side l h.val s n:ℝ) / levelβ l (10*h.val/z) n)
      atTop (𝓝 (s*z/10)) := by
  refine (((ratio_limit d h.pos p).mul_const z).div_const 10).congr ?_
  intro n
  rw [sideRatio,levelβ]
  field_simp

#print axioms fixed_level
#print axioms physical_size
#print axioms physical_side
end YMCS.Torus.WilsonLoop.Profile
