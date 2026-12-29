import SeamBudget
/-!
# Centering bounds for arbitrary plaquette lists including repetitions
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}

lemma rate_bound (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) : |energySum k N β| ≤ rate N β c := by
  have h := slope_bound d p b w
  rw [negative,abs_neg] at h
  exact h

lemma rate_scale (N : Shape) (c : ℝ) (z : 0 < β) :
    β / V N * rate N β c = 6 * exp c := by
  have h := Vpos N
  unfold rate
  field_simp

lemma Budget.center (v : Budget β k c Y) (h : |energySum k N β| ≤ rate N β c)
    (f : Place N → Place N) :
    ‖probe β k Y (pack f - (energySum k N β) • (1 : Test N))‖ ≤ 2 * rate N β c := by
  rw [map_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,two_mul]
  exact add_le_add (v.single _) ((mul_le_of_le_one_right (abs_nonneg _) v.unit).trans h)

lemma Budget.adjusted (v : Budget β k c Y) (h : |energySum k N β| ≤ rate N β c)
    (z : 0 < β) (f : Place N → Place N) :
    ‖probe β k Y (adjust N β k (pack f))‖ ≤ 12 * exp c := by
  have u := div_pos z (Vpos N)
  rw [adjust,norm_smul,abs_of_pos u]
  refine (mul_le_mul_of_nonneg_left (v.center h f) u.le).trans_eq ?_
  rw [mul_left_comm,rate_scale N c z]
  ring

theorem cross_bound (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (f g : Place N → Place N) :
    ‖probe β k 1 ((pack f - (energySum k N β) • (1 : Test N)) *
      (pack g - (energySum k N β) • (1 : Test N)))‖ ≤ 5 * rate N β c ^ 2 := by
  have u := empty d p b w
  have h := rate_bound d p b w
  have a := (abs_nonneg _).trans h
  rw [sub_mul,smul_mul_assoc,one_mul,mul_sub,mul_smul_comm,mul_one,map_sub,map_sub]
  refine (norm_sub_le _ _).trans (le_trans
    (add_le_add (norm_sub_le _ _) le_rfl) ?_)
  rw [norm_smul,norm_smul]
  refine (add_le_add (add_le_add (two_lists d p b w f g)
    (mul_le_mul h (u.single f) (norm_nonneg _) a))
    (mul_le_mul h (u.center h g) (norm_nonneg _) a)).trans_eq ?_
  ring

theorem adjusted_pair (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (f g : Place N → Place N) :
    ‖probe β k 1 (adjust N β k (pack f) * adjust N β k (pack g))‖ ≤ 180 * exp c ^ 2 := by
  have z : 0 < β := by linarith
  have u := div_pos z (Vpos N)
  rw [adjust,adjust,smul_mul_assoc,mul_smul_comm,norm_smul,norm_smul,abs_of_pos u,
    ← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_left (cross_bound d p b w f g) (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← mul_pow,rate_scale N c z]
  ring

#print axioms rate_bound
#print axioms Budget.center
#print axioms Budget.adjusted
#print axioms cross_bound
#print axioms adjusted_pair

end Seam

end YMCS.Marked.FiniteLevel.Flow
