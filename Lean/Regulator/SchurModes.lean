import MeshSymbol
import FourierMinimum

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}

/-! All site transforms are unitary in angles multiplied by √β. The
output is measured at β/l. Use one complexified color component. -/

abbrev Vec := Axis → ℂ
abbrev Data (M : Shape) := Mode M → Vec
abbrev Cov (M : Shape) := Mode M → Axis → ℝ
def Positive (C : Cov M) := ∀ p i, 0 < C p i
def k (p : Mode M) : Vec := diffSymbol p

lemma zero_k (M : Shape) : k (0 : Mode M) = 0 := by
  funext i
  simp [k,diffSymbol]

lemma k_ne {q : Mode M} (hq : q ≠ 0) : k q ≠ 0 := by
  intro h
  apply hq
  apply mode_ext
  intro i
  have f : q (Prediction.d M i) - 1 = 0 := congrFun h i
  simp [freq,sub_eq_zero.mp f]

lemma fold_zero (l : ℕ+) (M : Shape) : foldMode l M 0 = 0 := by
  ext x
  rfl

lemma fiber_ne {p : Mode (fine l M)} {q : Mode M} (hq : q ≠ 0)
    (h : p ∈ fiber l q) : p ≠ 0 := by
  rintro rfl
  exact hq ((mem_filter.mp h).2.symm.trans (fold_zero _ _))

lemma symbol_zero (l : ℕ+) (M : Shape) (i : Axis) :
    symbol l M 0 i = (l.val:ℂ)⁻¹ := by
  have nz : (l.val:ℂ) ≠ 0 := by exact_mod_cast l.property.ne'
  simp [symbol,Cells.factor,Wave.A,Wave.R,wave,nz]

def multiplier (l : ℕ+) (M : Shape) (p : Mode (fine l M)) : ℂ :=
  (wave p).A l.val (Prediction.d (fine l M)) / (l.val:ℂ)^2

lemma gradient_mode (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) :
    symbol l M p i * k p i = multiplier l M p * k (foldMode l M p) i := by
  let z := p (Prediction.d (fine l M) i)
  have geo : (wave p).R l.val (Prediction.d (fine l M) i) * l.val * (z-1) =
      z ^ l.val - 1 := by
    have nz : (l.val:ℂ) ≠ 0 := by exact_mod_cast l.property.ne'
    rw [Wave.R,div_mul_cancel₀ _ nz,Fin.sum_univ_eq_sum_range]
    exact geom_sum_mul z _
  rw [symbol,Cells.factor,multiplier,k,k,diffSymbol,diffSymbol,folded,← geo]
  have nz : (l.val:ℂ) ≠ 0 := by exact_mod_cast l.property.ne'
  change _ * (z-1) = _
  field_simp

def inverse (β : ℝ) (a : Data M) : Angle M :=
  ∑ p, (wave p).field (fun i => a p i / (Real.sqrt (β * Fintype.card (Site M)):ℂ))

lemma positive_scale {β : ℝ} (hb : 0 < β) (M : Shape) :
    (Real.sqrt (β * Fintype.card (Site M)):ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos
    (mul_pos hb (Nat.cast_pos.mpr Fintype.card_pos))).ne'

theorem normalized_inverse {β : ℝ} (hb : 0 < β) (a : Data M) :
    normalized β (inverse β a) = a := by
  funext q i
  rw [inverse,normalized,coeff_sum]
  simp_rw [coeff_wave]
  rw [Fintype.sum_ite_eq',mul_div_cancel₀ _ (positive_scale hb M)]

theorem inverse_normalized {β : ℝ} (hb : 0 < β) (u : Angle M) :
    inverse β (normalized β u) = u := by
  unfold inverse
  simp only [normalized,mul_div_cancel_left₀ _ (positive_scale hb M)]
  exact synthesis _

theorem scalar {β : ℝ} (hb : 0 < β) (a : Mode M → ℂ) :
    ∃ ψ : Site M → ℂ, ∀ q i, normalized β (fun x _ => ψ x) q i = a q := by
  let U := inverse β (fun p _ => a p)
  refine ⟨fun x => U x 0, fun q i => ?_⟩
  exact congrFun (congrFun (normalized_inverse hb (fun p _ => a p)) q) 0

lemma add (β : ℝ) (u v : Angle M) :
    normalized β (u + v) = normalized β u + normalized β v := by
  funext q i
  simp only [normalized,coeff,Pi.add_apply,mul_add,sum_add_distrib,add_div]

lemma sub (β : ℝ) (u v : Angle M) :
    normalized β (u - v) = normalized β u - normalized β v := by
  funext q i
  simp only [normalized,coeff,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_div]

def pull (l : ℕ+) (z : Data M) : Data (fine l M) :=
  fun p i => conj (symbol l M p i) * z (foldMode l M p) i

def Horizontal (z : Data M) :=
  z 0 = 0 ∧ ∀ p, orthogonal (k p) (z p)

lemma pull_horizontal {z : Data M} (hz : Horizontal z) (l : ℕ+) :
    Horizontal (pull l z) := by
  constructor
  · funext i
    simp [pull,fold_zero,hz.1]
  · exact fun p => pullback (gradient_mode l M p) (hz.2 _)

end
end YMCS.Torus.Schur
