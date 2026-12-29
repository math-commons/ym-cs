import SlabPadLimit

/-!
# Uniform cost from the adjusted partition function on comparable boxes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}
variable {x : Site N} {z : ℂ}
open XJ.Match.Cross.Gram
variable {X : Site (rect a b r r)} {Y : Site (rect a b t t)}
open BoxControl Shell.Unpaired
open Chart (dim)
variable {c d : ℕ} {w : Mesh 1} {f e : Axis}
open Five.Exterior.LimitRank (Accuracy Fast pref CloseAt)
open Real
variable {P : Period → ℝ} {μ ρ : ℝ}
open Five.Exterior
open ThermalBound (Scalar)

lemma bill_ratio (P : Period → ℝ) (a b : ℕ) (v : c ≤ d) (ρ : ℝ) :
    bill P a b c d =
      LimitRank.Z (Stress.rect P) ρ (length c) (length a) (length b) *
      LimitRank.Z (Stress.rect P) ρ (length (d-c)) (length a) (length b) /
      LimitRank.Z (Stress.rect P) ρ (length d) (length a) (length b) := by
  rw [bill,LimitRank.Z,LimitRank.Z,LimitRank.Z,← exp_add,← exp_sub]
  simp only [LimitRank.excess]
  congr 1
  have h : length (d-c) = length d - length c := by
    unfold BoxControl.length
    rw [Nat.cast_sub v]
    ring
  rw [h]
  ring

lemma ratio_bound {x y z D ε : ℝ} (h : 1 ≤ D) (q : ε ≤ D/2)
    (a : |x-D| ≤ ε) (b : |y-D| ≤ ε) (c : |z-D| ≤ ε) : x*y/z < (3*D)^2 := by
  have u := ThermalBound.box_range (by linarith : 0 < D) q a b
  rw [abs_le] at c
  rw [div_lt_iff₀ (by linarith : 0 < z)]
  have t : D^2 ≤ D^2 * D := le_mul_of_one_le_right (sq_nonneg _) h
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : D/2 ≤ z) (sq_nonneg D)]

lemma window (u : n ≤ c) (v : c ≤ 20*n) :
    length c ∈ Set.Icc ((n:ℝ)/2) (40*((n:ℝ)/2)) := by
  have h : (n:ℝ) ≤ c := by exact_mod_cast u
  have b : (c:ℝ) ≤ 20*n := by exact_mod_cast v
  unfold BoxControl.length
  constructor <;> linarith

def Affordable (l : ℕ) (K : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ a b d, n ≤ a → a ≤ 20*n → n ≤ b → b ≤ 20*n →
    2*n ≤ d → d ≤ 20*n → ∀ᶠ w in BoxControl.fine, toll l a b n d w ≤ K^2

theorem affordable (s : Scalar l r) : ∃ K, 1 ≤ K ∧ Affordable l K := by
  obtain ⟨P,z,d,μ,f,p,_,v,g⟩ := s
  have h : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  have y := ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith : -(μ/2) < 0))).const_mul (pref d))
  rw [mul_zero] at y
  have t : Tendsto (small d μ) atTop (𝓝 0) := y.congr fun n => by
    rw [small,← exp_nat_mul];congr 2;ring
  have k : (1:ℝ) ≤ d := by exact_mod_cast p
  refine ⟨3*(d:ℝ),by linarith,?_⟩
  filter_upwards [h.eventually (g 40),t.eventually (gt_mem_nhds
    (by linarith : 0 < (d:ℝ)/2)),eventually_ge_atTop 1] with n u e m
  intro a b j x X y Y h₁ h₂
  have w := toll_limit f (by omega : 0 < a) (by omega : 0 < b) m (by omega : n < j)
  refine (w.eventually (gt_mem_nhds ?_)).mono fun _ q => le_of_lt q
  rw [bill_ratio _ _ _ (by omega) z]
  have L := window x X
  have M := window y Y
  exact ratio_bound k e.le (u _ (window le_rfl (by omega : n ≤ 20*n)) _ L _ M)
    (u _ (window (by omega) (by omega)) _ L _ M) (u _ (window (by omega) h₂) _ L _ M)

#print axioms bill_ratio
#print axioms ratio_bound
#print axioms window
#print axioms affordable

end YMCS.Marked.Padding
