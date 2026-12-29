import VariationCurvature

/-!
# Real periods from powers with base length between one and two units
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Variation
open Torus Torus.ShortTrace
open LimitRank
variable {r m n j d : ℕ} {A B D E z x y u t s L ε δ μ : ℝ}
variable {W : ℕ → ℝ} {F : Box} {S : Spectrum F}

lemma divide_axis (a : 0 < L) (b : L ≤ t) :
    ∃ (m : ℕ) (u : ℝ), 0 < m ∧ (m:ℝ) ≤ t/L ∧ t = m*u ∧ L ≤ u ∧ u ≤ 2*L := by
  let m := ⌊t/L⌋₊
  have y := (one_le_div a).mpr b
  have p : 0 < m := Nat.floor_pos.mpr y
  have v : 0 < (m:ℝ) := by exact_mod_cast p
  have q : (m:ℝ) ≤ t/L := Nat.floor_le (zero_le_one.trans y)
  have r : t/L ≤ 2*m := by
    have i : 1 ≤ (m:ℝ) := by exact_mod_cast p
    have k : t/L < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨m,t/m,p,q,(mul_div_cancel₀ _ v.ne').symm,?_,?_⟩
  · rw [le_div_iff₀ v,mul_comm]
    exact (le_div_iff₀ a).mp q
  rw [div_le_iff₀ v, mul_right_comm]
  exact (div_le_iff₀ a).mp r

def charge (L t : ℝ) := 16*(t/L)^2

lemma charge_ge (p : 0 < L) (q : L ≤ t) : 1 ≤ charge L t := by
  have v := (one_le_div p).mpr q
  unfold charge
  nlinarith

theorem extend (S : Spectrum F) (p : 0 < L) (q : L ≤ t)
    (a : 0 < x) (b : 0 < y) (v : charge L t * ε ≤ 1)
    (h : ∀ u ∈ Set.Icc L (6*L), CloseAt F z d ε u x y) :
    CloseAt F z d (charge L t * ε) t x y := by
  obtain ⟨m,u,i,w,r,f,g⟩ := divide_axis p q
  have j := h u ⟨f,by linarith⟩
  have k := h (2*u) ⟨by linarith,by linarith⟩
  have l := h (3*u) ⟨by linarith,by linarith⟩
  have c : 0 ≤ ε := (abs_nonneg _).trans j
  have e : 16*(m:ℝ)^2*ε ≤ charge L t * ε := by
    unfold charge
    gcongr
  have o := trace_control (three S z (p.trans_le f) a b)
    (weights_sum S z (p.trans_le f) a b i) j k l i (e.trans v)
  rw [← r] at o
  exact o.trans (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16) (sq_nonneg _)) c) e)

lemma turn (h : Trace F) (a : 0 < t) (b : 0 < x) (c : 0 < y)
    (g : CloseAt F z d ε t x y) : CloseAt F z d ε y t x := by
  unfold CloseAt LimitRank.Z at g ⊢
  rwa [excess_turn h a b c] at g

#print axioms divide_axis
#print axioms charge_ge
#print axioms extend
#print axioms turn

end YMCS.Five.Exterior.Variation
