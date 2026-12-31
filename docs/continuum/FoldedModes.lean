import SquareGreen
import LaplacianShell
import ParityDiffGap
/-!
# Difference multipliers and the folded frequency shells
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}
open YMCS.Curvature.Block.Wilson.Differences (extent extent_cost extent_zero)
open YMCS.CloverTail (Spatial.radius)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
abbrev Mode (m : ℕ+) := Fourier.Grid m
abbrev Move := Axis × Bool

def shift (m : ℕ+) (p : Move) : Point m :=
  if p.2 then -stepVec m p.1 else stepVec m p.1

def symb (p : Move) (r : Mode m) := 1 - charOf r (shift m p)

lemma char_unit (r : Mode m) (x : Point m) : ‖charOf r x‖ = 1 := by
  have h := mono_kernel r x x
  rw [sub_self,AddChar.map_zero_eq_one,Complex.mul_conj'] at h
  have b : ‖charOf r x‖^2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (charOf r x)]

lemma stiffness_range (r : Mode m) : 0 ≤ stiffness r ∧ stiffness r ≤ 12 := by
  have u (a : Fin m.val) : omega m a ≤ 4 := lap_le _
  unfold stiffness denom
  constructor
  · exact add_nonneg (add_nonneg (omega_nn _ _) (omega_nn _ _)) (omega_nn _ _)
  · linarith [u r.1,u r.2.1,u r.2.2]

lemma symb_bound (p : Move) (r : Mode m) : ‖symb p r‖ ≤ √(stiffness r) := by
  have a (k : ℕ) : ‖Fourier.slope m k‖^2 = omega m k := by
    have e := slope_sq m k
    rw [Complex.mul_conj'] at e
    exact_mod_cast e
  have h (i : Axis) : omega m (pitchOf r i) ≤ stiffness r := by
    have x := omega_nn m r.1
    have y := omega_nn m r.2.1
    have z := omega_nn m r.2.2
    fin_cases i <;> simp [pitchOf,pitch,stiffness,denom] <;> linarith
  have z : ‖symb p r‖ = ‖Fourier.slope m (pitchOf r p.1)‖ := by
    rw [symb,norm_sub_rev,shift,charOf]
    split
    · rw [tone_back,← map_one (starRingEnd ℂ),← map_sub,RCLike.norm_conj]
      rfl
    · rw [tone_step]; rfl
  rw [z]
  exact Real.le_sqrt_of_sq_le ((a _).trans_le (h p.1))

def modeSite (r : Mode m) : Point m := fun i => ↑(pitchOf r i)

lemma modeSite_inj (m : ℕ+) : Function.Injective (@modeSite m) := by
  intro r s e
  have k (t : Mode m) (i : Axis) : (modeSite t i).val = pitchOf t i := by
    change (↑(pitchOf t i) : ZMod m.val).val = _
    rw [ZMod.val_natCast_of_lt]
    fin_cases i
    · exact t.1.isLt
    · exact t.2.1.isLt
    · exact t.2.2.isLt
  have v (i : Axis) : pitchOf r i = pitchOf s i := by rw [← k,← k,e]
  exact Prod.ext (Fin.ext (v 0)) (Prod.ext (Fin.ext (v 1)) (Fin.ext (v 2)))

lemma mode_radius (r : Mode m) : YMCS.CloverTail.Spatial.radius 0 (modeSite r) = extent r := by
  have e (i : Fin m.val) : (↑(i.val) : ZMod m.val).valMinAbs.natAbs =
      YMCS.Curvature.Block.Shell.radius i := by
    rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast_of_lt i.isLt]
    rfl
  rw [YMCS.CloverTail.Spatial.split_radius]
  simp only [YMCS.Ward.Path.offset,Pi.zero_apply,sub_zero]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (e r.1) (e r.2.1)) (e r.2.2)

theorem frequency_count (m : ℕ+) (n : ℕ) :
    #{r : Mode m | extent r = n} ≤ 8 * (n+1)^2 := by
  refine le_trans (card_le_card_of_injOn modeSite ?_ (modeSite_inj m).injOn)
    (YMCS.CloverTail.Spatial.count_shell (0 : Point m) n)
  exact fun r hr => mem_filter.mpr ⟨mem_univ _,(mode_radius r).trans (mem_filter.mp hr).2⟩

#print axioms symb_bound
#print axioms frequency_count

end YMCS.Torus.ParityClover.Grid.Cube
end
