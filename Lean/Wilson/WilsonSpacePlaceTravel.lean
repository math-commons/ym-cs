import WilsonSpacePlaceInvert
/-!
# Bounding the phase change for a displaced contour
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


variable {G : Type} [AddCommGroup G] [Fintype G]
    {K : G → ℂ} (a : LinkRP.formPositive (fun x y => K (x-y)))


def phase (χ : AddChar G ℂ) (v : G) := ‖χ v - 1‖

lemma phase_bound (χ : AddChar G ℂ) (v : G) : phase χ v ≤ 2 := by
  rw [phase]
  exact (norm_sub_le _ _).trans_eq (by rw [χ.norm_apply,norm_one];norm_num)

lemma phase_neg (χ : AddChar G ℂ) (v : G) : phase χ (-v) = phase χ v := by
  rw [phase,phase,χ.map_neg_eq_inv,Complex.inv_eq_conj (χ.norm_apply v)]
  simpa using RCLike.norm_conj (χ v - 1)

lemma phase_cost (χ : AddChar G ℂ) (v : G) :
    0 ≤ 1 - (χ v).re ∧ 1 - (χ v).re ≤ phase χ v := by
  refine ⟨sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (χ.norm_apply v)),?_⟩
  rw [phase,norm_sub_rev,← Complex.one_re,← Complex.sub_re]
  exact Complex.re_le_norm _

lemma phase_add (χ : AddChar G ℂ) (x y : G) :
    phase χ (x+y) ≤ phase χ x + phase χ y := by
  rw [phase,χ.map_add_eq_mul,
    show χ x * χ y - 1 = (χ x - 1)*χ y + (χ y - 1) by ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,χ.norm_apply,mul_one]
  rfl

lemma phase_nsmul (χ : AddChar G ℂ) (v : G) (m : ℕ) :
    phase χ (m • v) ≤ m * phase χ v := by
  induction m with
  | zero => simp [phase]
  | succ m h =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (phase_add χ _ _).trans (add_le_add h le_rfl)

theorem phase_zsmul (χ : AddChar G ℂ) (v : G) (m : ℤ) :
    phase χ (m • v) ≤ |(m:ℝ)| * phase χ v := by
  cases m with
  | ofNat m => simpa using phase_nsmul χ v m
  | negSucc m =>
    rw [show Int.negSucc m = -((m+1:ℕ):ℤ) by omega,neg_smul,phase_neg,
      Int.cast_neg,abs_neg,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),natCast_zsmul]
    exact phase_nsmul χ v (m+1)

#print axioms phase_bound
#print axioms phase_cost
#print axioms phase_add
#print axioms phase_zsmul
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
