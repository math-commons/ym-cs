import TorusCells
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
open Finset
namespace YMCS.Torus.Cells
open YMCS.TreeQuotient
noncomputable section
open scoped Classical
variable {l : ℕ+} {M : Shape}

/-! Unitary site Fourier transform on the two actual periodic lattices.
Characters restrict along the corner embedding. This description of
the fibers also works on one-site factors and at all ties. -/

abbrev Mode (M : Shape) := AddChar (Site M) ℂ
abbrev Angle (M : Shape) := YMCS.TreeQuotient.Field (Site M) Axis

def cornerHom (l : ℕ+) (M : Shape) : Site M →+ Site (fine l M) where
  toFun := start l
  map_zero' := by funext i; simp [start]
  map_add' x y := by
    funext i
    simp only [start,Pi.add_apply,ZMod.val_add]
    exact (scale l.val ((x i).val + (y i).val) (M i).val).trans (by
      rw [Nat.mul_add,Nat.cast_add]
      rfl)

def foldMode (l : ℕ+) (M : Shape) (p : Mode (fine l M)) : Mode M :=
  p.compAddMonoidHom (cornerHom l M)

def wave (p : Mode M) : Wave (Site M) := ⟨p,p.map_zero_eq_one,p.map_add_eq_mul⟩

lemma volume_scale (l : ℕ+) (M : Shape) :
    Fintype.card (Site (fine l M)) = l.val^3 * Fintype.card (Site M) := by
  have count (N : Shape) : Fintype.card (Site N) = ∏ i, (N i).val := by
    simp only [Site,Fintype.card_pi,ZMod.card]
  rw [count,count]
  simp [fine,prod_mul_distrib,Axis]

lemma nzVolume (M : Shape) : (Fintype.card (Site M) : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

def coeff (u : Angle M) (p : Mode M) (i : Axis) : ℂ :=
  (∑ x, p (-x) * u x i) / (Fintype.card (Site M) : ℂ)

lemma coeff_wave (p q : Mode M) (a : Axis → ℂ) (i : Axis) :
    coeff ((wave p).field a) q i = if p = q then a i else 0 := by
  have e (x : Site M) : q (-x) * (wave p).field a x i = (p-q) x * a i := by
    change _ * (p x * _) = _
    rw [AddChar.sub_apply]
    ring
  rw [coeff]
  simp only [e,← sum_mul]
  simp only [AddChar.sum_eq_ite,sub_eq_zero]
  split
  · exact mul_div_cancel_left₀ _ (nzVolume M)
  · simp

theorem synthesis (u : Angle M) :
    (∑ p : Mode M, (wave p).field (coeff u p)) = u := by
  funext y i
  simp only [Finset.sum_apply]
  change ∑ p : Mode M, p y * coeff u p i = u y i
  simp only [coeff,← mul_div_assoc,Finset.mul_sum,← sum_div]
  rw [sum_comm]
  have e (x : Site M) (p : Mode M) :
      p y * (p (-x) * u x i) = p (y-x) * u x i := by
    rw [sub_eq_add_neg,p.map_add_eq_mul,mul_assoc]
  simp only [e,← sum_mul,AddChar.sum_apply_eq_ite,sub_eq_zero,ite_mul,zero_mul]
  rw [Fintype.sum_ite_eq,mul_div_cancel_left₀ _ (nzVolume M)]

lemma path_sum {J : Type*} [Fintype J] (u : J → Angle M) (x : Site M) (w : Word Axis) :
    path (Prediction.d M) (∑ j, u j) x w =
      ∑ j, path (Prediction.d M) (u j) x w := by
  induction w generalizing x with
  | nil => simp [path]
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    cases b <;> simp [path,ih,edge,sum_add_distrib,Finset.sum_apply]

lemma straight_sum {J : Type*} [Fintype J] (u : J → Angle (fine l M)) :
    (grid l M).straight (∑ j, u j) = ∑ j, (grid l M).straight (u j) := by
  funext y i
  simp only [Grid.straight,Finset.sum_apply]
  change (∑ r, (grid l M).w r * path (Prediction.d (fine l M)) (∑ j, u j)
    (start l y + offset (Prediction.d (fine l M)) (walks l r)) (segment i l.val)) = _
  simp only [path_sum,mul_sum]
  exact sum_comm

lemma coeff_sum {J : Type*} [Fintype J] (u : J → Angle M) (q : Mode M) (i : Axis) :
    coeff (∑ j, u j) q i = ∑ j, coeff (u j) q i := by
  simp only [coeff,Finset.sum_apply,mul_sum,← sum_div]
  rw [sum_comm]

def factor (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) : ℂ :=
  (wave p).R l.val (Prediction.d (fine l M) i) * (wave p).A l.val (Prediction.d (fine l M))

lemma straight_wave (p : Mode (fine l M)) (a : Axis → ℂ) :
    (grid l M).straight ((wave p).field a) =
      (wave (foldMode l M p)).field (fun i => l.val * factor l M p i * a i) := by
  funext y i
  rw [(wave p).straight_symbol (grid l M) rfl l.property (positions _) (fun _ => rfl)]
  change p (start l y) * a i * (l.val * (wave p).R l.val (Prediction.d (fine l M) i))
      * (wave p).A l.val (Prediction.d (fine l M)) =
    p (start l y) * (l.val * factor l M p i * a i)
  unfold factor
  ring

def fiber (l : ℕ+) (q : Mode M) := univ.filter fun p => foldMode l M p = q

theorem aliases (u : Angle (fine l M)) (q : Mode M) (i : Axis) :
    coeff ((grid l M).straight u) q i =
      ∑ p ∈ fiber l q, (l.val : ℂ) * factor l M p i * coeff u p i := by
  conv_lhs => rw [← synthesis u,straight_sum,coeff_sum]
  simp only [straight_wave,coeff_wave,fiber,sum_filter]

theorem fiber_card (l : ℕ+) (q : Mode M) : (fiber l q).card = l.val^3 := by
  have inj : Function.Injective (cornerHom l M) :=
    Function.LeftInverse.injective (g := parent l M) (fun y => parent_start y)
  have total : (∑ p : Mode (fine l M), ∑ y, (foldMode l M p - q) y) =
      (Fintype.card (Site (fine l M)) : ℂ) := by
    rw [sum_comm]
    have f (p : Mode (fine l M)) (y : Site M) :
        (foldMode l M p - q) y = p (cornerHom l M y) * q (-y) :=
      AddChar.sub_apply _ _ _
    have z (y : Site M) : cornerHom l M y = 0 ↔ y = 0 := map_eq_zero_iff _ inj
    simp only [f,← sum_mul,AddChar.sum_apply_eq_ite,z,ite_mul,zero_mul]
    rw [Fintype.sum_ite_eq',neg_zero,q.map_zero_eq_one,mul_one]
  simp only [AddChar.sum_eq_ite,sub_eq_zero,← sum_filter,volume_scale] at total
  change (∑ _p ∈ fiber l q, (Fintype.card (Site M) : ℂ)) = _ at total
  rw [sum_const,nsmul_eq_mul,Nat.cast_mul] at total
  exact_mod_cast mul_right_cancel₀ (nzVolume M) total

/-- The mode amplitude in angles scaled by the square root of the
inverse coupling and with the unitary Fourier convention. -/
def normalized (β : ℝ) (u : Angle M) (p : Mode M) (i : Axis) : ℂ :=
  (Real.sqrt (β * Fintype.card (Site M)) : ℂ) * coeff u p i

lemma scale_factor (l : ℕ+) (M : Shape) (β : ℝ) :
    (Real.sqrt (β * Fintype.card (Site (fine l M))) : ℂ) =
      (l.val : ℂ)^2 * (Real.sqrt ((β / l.val) * Fintype.card (Site M)) : ℂ) := by
  have hl : (l.val : ℝ) ≠ 0 := by exact_mod_cast l.property.ne'
  have e : β * (Fintype.card (Site (fine l M)) : ℝ) =
      ((l.val:ℝ)^2)^2 * (β/l.val * Fintype.card (Site M)) := by
    rw [volume_scale,Nat.cast_mul,Nat.cast_pow]
    field_simp
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
  push_cast
  rfl

def symbol (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) : ℂ :=
  factor l M p i / l.val

theorem normalized_aliases (β : ℝ) (u : Angle (fine l M)) (q : Mode M) (i : Axis) :
    normalized (β/l.val) ((grid l M).straight u) q i =
      ∑ p ∈ fiber l q, symbol l M p i * normalized β u p i := by
  rw [normalized,aliases,mul_sum]
  refine sum_congr rfl (fun p _ => ?_)
  rw [symbol,normalized,scale_factor]
  have hl : (l.val : ℂ) ≠ 0 := by exact_mod_cast l.property.ne'
  field_simp

def diffSymbol (q : Mode M) (i : Axis) := q (Prediction.d M i) - 1

lemma translated (f : Site M → ℂ) (q : Mode M) (z : Site M) :
    (∑ x, q (-x) * f (x + z)) = q z * ∑ x, q (-x) * f x := by
  rw [mul_sum,← Equiv.sum_comp (Equiv.addRight z) (fun x => q z * (q (-x) * f x))]
  refine sum_congr rfl (fun x _ => ?_)
  rw [Equiv.coe_addRight,← mul_assoc,← q.map_add_eq_mul,show z + -(x + z) = -x by abel]

theorem normalized_grad (β : ℝ) (f : Site M → ℂ) (q : Mode M) (i : Axis) :
    normalized β (grad (Prediction.d M) f) q i =
      diffSymbol q i * normalized β (fun x _ => f x) q i := by
  unfold normalized coeff diffSymbol grad
  simp only [mul_sub,sum_sub_distrib,translated]
  ring

theorem normalized_curl (β : ℝ) (u : Angle M) (q : Mode M) (i j : Axis) :
    normalized β (fun x _ => curl (Prediction.d M) u x i j) q i =
      diffSymbol q i * normalized β u q j - diffSymbol q j * normalized β u q i := by
  unfold normalized coeff diffSymbol curl
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [translated (fun x => u x j),translated (fun x => u x i)]
  ring

/-- Full first variation, including the gradient from both end legs. -/
theorem prediction_modes (β : ℝ) (u : Angle (fine l M)) (q : Mode M) (i : Axis) :
    normalized (β/l.val) ((grid l M).full u) q i =
      (∑ p ∈ fiber l q, symbol l M p i * normalized β u p i) -
      diffSymbol q i * normalized (β/l.val) (fun y _ => (grid l M).leg u y) q i := by
  rw [Grid.detour,← normalized_aliases,← normalized_grad]
  unfold normalized coeff
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,sub_div]
  rfl

open scoped ComplexConjugate

lemma inv_char (p : Mode M) (x : Site M) : conj (p x) = p (-x) := by
  rw [← AddChar.inv_apply_eq_conj,p.map_neg_eq_inv]

lemma expand_norm (u v : Angle M) (i : Axis) :
    (∑ x, conj (u x i) * v x i) =
      ∑ p, Fintype.card (Site M) * (conj (coeff u p i) * coeff v p i) := by
  have hu (x : Site M) : u x i = ∑ p, p x * coeff u p i := by
    have e := congrArg (fun a : Angle M => a x i) (synthesis u)
    simp only [Finset.sum_apply] at e
    exact e.symm
  simp only [hu,map_sum,map_mul,inv_char,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun p _ => ?_)
  have e (x : Site M) :
      p (-x) * conj (coeff u p i) * v x i = conj (coeff u p i) * (p (-x) * v x i) := by ring
  simp only [e,← mul_sum]
  unfold coeff
  have nz := nzVolume M
  field_simp

theorem parseval {β : ℝ} (hb : 0 ≤ β) (u v : Angle M) (i : Axis) :
    (∑ p, conj (normalized β u p i) * normalized β v p i) =
      (β : ℂ) * ∑ x, conj (u x i) * v x i := by
  rw [expand_norm,mul_sum]
  refine sum_congr rfl (fun p _ => ?_)
  have e : (Real.sqrt (β * Fintype.card (Site M)) : ℂ)^2 =
      (β:ℂ) * Fintype.card (Site M) := by
    exact_mod_cast Real.sq_sqrt (mul_nonneg hb (Nat.cast_nonneg _))
  rw [normalized,normalized,map_mul,Complex.conj_ofReal]
  linear_combination (conj (coeff u p i) * coeff v p i) * e

lemma folded (p : Mode (fine l M)) (i : Axis) :
    foldMode l M p (Prediction.d M i) = p (Prediction.d (fine l M) i) ^ l.val := by
  change p (start l (Prediction.d M i)) = _
  have a := aligned (l := l) (0 : Site M) i
  rw [zero_add,show start l (0 : Site M) = 0 from (cornerHom l M).map_zero,zero_add] at a
  rw [a]
  exact (wave p).power _ _

/-- The finite Fourier coefficient of the actual matrix-valued compact
prediction differentiated at the vacuum, including the output gradient.
The forward direction of each edge is based at its initial site. -/
theorem derivative_modes {U : ℝ → YMCS.Torus.Field (fine l M)}
    {v : Site (fine l M) × Axis → Block}
    (h : ∀ x, Prediction.Jet (fun t => (U t x).val) (v x))
    (β : ℝ) (q : Mode M) (a : Axis) (i j : Color) :
    HasDerivAt (fun t => normalized (β/l.val)
        (fun y b => predict l M (U t) y b i j) q a)
      ((∑ p ∈ fiber l q, symbol l M p a * normalized β (Prediction.component v i j) p a)
      - diffSymbol q a * normalized (β/l.val)
          (fun y _ => (grid l M).leg (Prediction.component v i j) y) q a) 0 := by
  rw [← prediction_modes]
  unfold normalized coeff
  apply HasDerivAt.const_mul
  apply HasDerivAt.div_const
  exact HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
    (derivative h y a i j).const_mul (q (-y))

end
end YMCS.Torus.Cells
