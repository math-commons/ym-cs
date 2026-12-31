import ParityResponse
import CurlMoment

/-!
# A sign test with the actual finite Maxwell line

Use N = 8 m n sites on each side, n = 2(j+1) lattice steps between
the fields and no rounding of either insertion. Only a one-sided
error estimate is needed on this family at one fixed m.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace YMCS.Torus.ParityClover.Grid
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.LinkRP

variable {L g : ℝ} (m : ℕ+) (j : ℕ)

def gap := 2 * (j + 1)
def count := 8 * m.val * gap j
def fraction := 1 / (16 * (m.val : ℝ))

lemma large : gap j + 2 ≤ count m j := by
  have p := m.property
  have h : 8 * gap j ≤ 8 * m.val * gap j :=
    Nat.mul_le_mul_right (gap j) (Nat.le_mul_of_pos_right 8 p)
  unfold count gap at *
  omega

lemma count_pos : 0 < (count m j : ℝ) := by
  have := large m j
  exact_mod_cast (show 0 < count m j by omega)

lemma geom (hL : 0 < L) : Geometry L (fraction m) := by
  have h : (1:ℝ) ≤ m.val := by exact_mod_cast m.property
  refine ⟨hL, by unfold fraction; positivity, ?_⟩
  unfold fraction
  rw [div_lt_iff₀ (by positivity)]
  linarith

def grid (hL : 0 < L) : Mesh L where
  a := L / count m j
  pos := div_pos hL (count_pos m j)
  sides := cube ⟨count m j, by have := large m j; omega⟩
  counts _ := by change 2 ≤ count m j; have := large m j; omega
  ref := ⟨count m j, by have := large m j; omega⟩
  ref_count := by change 2 ≤ count m j; have := large m j; omega
  nearest := by
    change |L / count m j * count m j - L| ≤ _
    rw [div_mul_cancel₀ _ (count_pos m j).ne', sub_self, abs_zero]
    exact (half_pos (div_pos hL (count_pos m j))).le

def index (r : Fin 2) := if r = 0 then j+1 else count m j - (j+1)

def obs (hL : 0 < L) : Observation L 2 where
  grid := grid m j hL
  node r i := if i = 2 then ↑(index m j r) else 0
  turns _ _ := 0

lemma coord : ((j+1 : ℕ) : ℝ) / count m j = fraction m := by
  have p := m.property
  unfold fraction count gap
  push_cast
  field_simp
  ring

lemma exact_sites (hL : 0 < L) :
    sample (obs m j hL) = sites L (fraction m) := by
  have h := large m j
  unfold gap at h
  apply Prod.ext
  · funext i
    exact div_mul_cancel₀ L (count_pos m j).ne'
  funext r i
  have hi : index m j r < count m j := by unfold index; split <;> omega
  change (((if i = 2 then ↑(index m j r) else 0 : ZMod (count m j)).val : ℝ) /
    count m j + ((0 : ℤ) : ℝ)) = _
  rw [Int.cast_zero,add_zero]
  by_cases ht : i = 2
  · rw [if_pos ht,ZMod.val_natCast_of_lt hi]
    subst i
    fin_cases r
    · exact coord m j
    change ((count m j - (j+1) : ℕ) : ℝ) / count m j = 1 - fraction m
    rw [Nat.cast_sub (by omega),sub_div, div_self (count_pos m j).ne',coord]
  rw [if_neg ht,ZMod.val_zero, Nat.cast_zero,zero_div]
  fin_cases r
  · change 0 = point (fraction m) () i
    simp [point,ht]
  change 0 = turn (point (fraction m) ()) i
  simp [turn,point,ht]

theorem fine (hL : 0 < L) :
    Tendsto (fun j => obs m j hL) atTop
      (approach fieldNode (sites L (fraction m))) := by
  have big : Tendsto (count m) atTop atTop :=
    tendsto_atTop_mono (fun j => by change j ≤ count m j; have h := large m j; unfold gap at h; omega)
      tendsto_id
  have small := (tendsto_const_nhds (x := L)).div_atTop (tendsto_natCast_atTop_atTop.comp big)
  apply tendsto_comap_iff.mpr
  change Tendsto (fun j => (L / count m j, sample (obs m j hL))) _ _
  simp_rw [exact_sites]
  exact small.prodMk_nhds tendsto_const_nhds

def maxwell := (gap j : ℝ)^3 *
  (Axial.Fourier.cov Axial.Fourier.rowX Axial.Fourier.rowX (count m j) (gap j)).re

theorem maxwell_bound : maxwell m j ≤ -Axial.minimum := by
  have two : 2 ≤ gap j := by unfold gap; omega
  rw [maxwell, Axial.Fourier.real_line two (large m j)]
  exact neg_le_neg (Axial.line_bound rfl m.property (by omega))

def scaled (g : ℝ) (hL : 0 < L) :=
  distance L (fraction m)^5 * (numerator g (obs m j hL) / scale g (obs m j hL))

theorem scaled_limit (hg : 0 < g) (hL : 0 < L) :
    Tendsto (fun j => scaled m j g hL) atTop
      (𝓝 (distance L (fraction m)^5 * (mixed hg (geom m hL) 1).im)) :=
  ((bare_limit hg (geom m hL)).comp (fine m hL)).const_mul _

/-- A single sequence of explicit periodic cubes is sufficient and necessary.
The distance is L/(8 m) for every j. -/
theorem signal_iff (hg : 0 < g) (hL : 0 < L) :
    Signal hg (geom m hL) ↔ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ j in atTop, scaled m j g hL ≤ -δ := by
  have f := scaled_limit m hg hL
  have p := pow_pos (geom m hL).distance_pos 5
  constructor
  · intro h
    have a := mul_neg_of_pos_of_neg p h.negative
    exact ⟨-(_ * (mixed hg (geom m hL) 1).im) / 2, half_pos (neg_pos.mpr a),
      (f.eventually (ge_mem_nhds (by linarith))).frequently⟩
  rintro ⟨δ, hδ, u⟩
  have v := (le_of_tendsto_of_frequently f u).trans_lt (neg_neg_of_pos hδ)
  exact signal_of_negative hg _ (neg_of_mul_neg_right v p.le)

/-- It suffices for the signed integral to retain half of the predicted
negative response. The odd line B and the estimate are still required.
There is no continuum line-limit assumption, nor any small-d limit. -/
theorem signal_of_half (hg : 0 < g) (hL : 0 < L) (B : ℕ → ℝ)
    {b : ℝ} (hb : 0 < b)
    (keep : ∃ᶠ j in atTop, b ≤ B j ∧
      scaled m j g hL - 6 * maxwell m j * B j ≤ 3 * (-maxwell m j) * B j) :
    Signal hg (geom m hL) := by
  apply (signal_iff m hg hL).mpr
  refine ⟨3 * Axial.minimum * b, mul_pos (mul_pos (by norm_num) Axial.positive) hb, ?_⟩
  apply keep.mono
  rintro j ⟨low, err⟩
  have v : Axial.minimum ≤ -maxwell m j := by linarith [maxwell_bound m j]
  have p := mul_le_mul v low hb.le (Axial.positive.le.trans v)
  linarith only [err,p]

#print axioms fine
#print axioms maxwell_bound
#print axioms scaled_limit
#print axioms signal_iff
#print axioms signal_of_half
end YMCS.Torus.ParityClover.Grid
end
