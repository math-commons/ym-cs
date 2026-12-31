import ParityPhysicalGrid
/-!
# Actual signed starts with a single stopping grid

For small positive cube side L the signed construction produces
a ladder of arbitrary depth. The existence proof includes the
Wilson determinant from the start.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

variable (S : LadderScheme l τ 1)

def stop (L g : ℝ) (r : ℕ+) := ((topCount r).val:ℝ) / (L*g/4)

lemma stop_limit (hg : 0 < g) (hL : 0 < L) : Tendsto (stop L g) atTop atTop := by
  have q : Tendsto (fun r : ℕ+ => (r.val:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop.2 fun n =>
      (eventually_ge_atTop (⟨n+1,by omega⟩ : ℕ+)).mono fun m h =>
        le_trans (Nat.le_succ n) h
  have f := (q.const_mul_atTop (by norm_num : (0:ℝ) < 16)).atTop_mul_const
    (show 0 < (L*g/4)⁻¹ by positivity)
  refine f.congr (fun m => ?_)
  change 16 * (m.val:ℝ) * (L*g/4)⁻¹ = ((↑(16*m.val):ℝ)) / (L*g/4)
  simp only [div_eq_mul_inv,Nat.cast_mul,Nat.cast_ofNat]

def available (L g : ℝ) (r : ℕ+) :=
  ∀ n : ℕ, 0 < n → ∃ M : Shape,
    (∀ i, ((Cells.fine l M) i).val = l.val^n * (topCount r).val) ∧
    Nonempty (Bare.FirstCut S.setup S.rate S.bound M (stop L g r * (l.val:ℝ)^n))

theorem signed_start (hg : 0 < g) (hL : 0 < L)
    (pp : SourceLadders S.setup S.rate S.bound S.volume S.slope S.rate₀)
    (small : (L*g/4)^3 ≤ S.volume) :
    ∀ᶠ r : ℕ+ in atTop, available S L g r := by
  have a : 0 < L*g/4 := by positivity
  obtain ⟨A,_,h⟩ := pp (L*g/4) a
  filter_upwards [(stop_limit hg hL).eventually h] with r ready
  have pos : 0 < stop L g r := div_pos (by positivity) a
  have fit : WindowSize (L*g/4) S.volume (stop L g r) (cube (topCount r)) := by
    have e (i : Axis) : (((cube (topCount r)) i).val:ℝ) = L*g/4 * stop L g r :=
      (mul_div_cancel₀ _ a.ne').symm
    obtain ⟨x,y⟩ := exact_size e
    exact ⟨x,y.trans (mul_le_mul_of_nonneg_right small (pow_pos pos _).le)⟩
  intro n hn
  obtain ⟨_,_,_,_,_,path,gen⟩ := ready _ fit n
  exact Bare.first_cut path gen hn

#print axioms signed_start
end YMCS.Torus.ParityClover.Grid
end
