import FreeValue
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}

abbrev Fits (M : Shape) (n : ℕ+) := ∀ i, (M i).val ∣ n.val

lemma bigger (l : ℕ+) (h : Fits M n) : Fits (fine l M) (n*l) := by
  intro i
  change l.val * (M i).val ∣ n.val * l.val
  rw [mul_comm n.val]
  exact Nat.mul_dvd_mul_left _ (h i)

def proj (h : Fits M n) : Big n →+ Site M where
  toFun X i := ZMod.castHom (h i) _ (X i.succ)
  map_add' := by intros; funext i; exact map_add _ _ _
  map_zero' := by funext i; simp

lemma project (h : Fits M n) (X : Big n) (i : Axis) :
    proj h X i = ZMod.castHom (h i) _ (X i.succ) := rfl

lemma spatial (h : Fits M n) (i : Axis) :
    proj h (YM.Lattice.step i.succ) = Prediction.d M i := by
  funext j
  rw [project, YM.Lattice.step_apply, Prediction.d]
  by_cases e : j = i
  · subst j; rw [if_pos rfl, map_one, Pi.single_eq_same]
  · rw [if_neg (fun q => e (Fin.succ_inj.mp q)), map_zero, Pi.single_eq_of_ne e]

lemma time (h : Fits M n) : proj h (YM.Lattice.step 0) = 0 := by
  funext i
  simp [project]

abbrev Fiber (h : Fits M n) (x : Site M) := {X : Big n // proj h X = x}

def rep (h : Fits M n) (x : Site M) : Fiber h x :=
  ⟨Fin.cons 0 (fun i => (↑(x i).val : ZMod n.val)), by
    funext i; rw [project, Fin.cons_succ, map_natCast, ZMod.natCast_zmod_val]⟩

instance inhabitedFiber (h : Fits M n) (x : Site M) : Nonempty (Fiber h x) := ⟨rep h x⟩

def shift (h : Fits M n) (x : Site M) (v : Big n) :
    Fiber h x ≃ Fiber h (x + proj h v) where
  toFun X := ⟨X.val+v, by rw [map_add,X.property]⟩
  invFun X := ⟨X.val-v, by rw [map_sub,X.property,add_sub_cancel_right]⟩
  left_inv _ := Subtype.ext (add_sub_cancel_right _ _)
  right_inv _ := Subtype.ext (sub_add_cancel _ _)

def copies (h : Fits M n) := Fintype.card (Fiber h 0)

lemma equal_size (h : Fits M n) (x : Site M) : Fintype.card (Fiber h x) = copies h := by
  have e := Fintype.card_congr (shift h 0 (rep h x).val)
  rw [(rep h x).property, zero_add] at e
  exact e.symm

lemma sum_fibers (h : Fits M n) (g : Big n → ℝ) :
    (∑ X, g X) = ∑ x : Site M, ∑ X : Fiber h x, g X.val := by
  rw [← Fintype.sum_sigma']
  exact (Fintype.sum_equiv (Equiv.sigmaFiberEquiv (proj h)) _ g (fun _ => rfl)).symm

lemma count (h : Fits M n) : Fintype.card (Site M) * copies h = n.val ^ 4 := by
  rw [← YM.Lattice.site_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv (proj h)),
    Fintype.card_sigma]
  simp [equal_size]
lemma copies_pos (h : Fits M n) : 0 < (copies h : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma magnify (l : ℕ+) (h : Fits M n) : copies (bigger l h) = l.val * copies h := by
  have e : Fintype.card (Site (fine l M)) = l.val ^ 3 * Fintype.card (Site M) := by
    unfold Site
    rw [Fintype.card_pi, Fintype.card_pi]
    simp only [fine, PNat.mul_coe, ZMod.card, prod_mul_distrib,
      prod_const,card_univ,Axis,Fintype.card_fin]
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Site (fine l M)))
  rw [count, e, PNat.mul_coe]
  calc
    _ = l.val ^ 4 * (Fintype.card (Site M) * copies h) := by rw [count]; ring
    _ = _ := by ring

def avg {ι : Type} [Fintype ι] (g : ι → ℝ) := (Fintype.card ι : ℝ)⁻¹ * ∑ i, g i

lemma avg_const {ι : Type} [Fintype ι] [Nonempty ι] (x : ℝ) :
    avg (fun _ : ι => x) = x := by
  rw [avg, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

lemma avg_sub {ι : Type} [Fintype ι] (g k : ι → ℝ) :
    avg (fun i => g i - k i) = avg g - avg k := by
  rw [avg, sum_sub_distrib, mul_sub]; rfl

lemma avg_sum {ι κ : Type} [Fintype ι] (s : Finset κ) (g : ι → κ → ℝ) :
    avg (fun i => ∑ j ∈ s, g i j) = ∑ j ∈ s, avg (fun i => g i j) := by
  simp only [avg, ← mul_sum]
  rw [sum_comm]

lemma avg_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (g : ι → ℝ)
    (k : κ → ℝ) (he : ∀ i, g i = k (e i)) : avg g = avg k := by
  rw [avg, avg, Fintype.card_congr e, Fintype.sum_equiv e g k he]

def reduce (h : Fits M n) (g : Big n → ℝ) (x : Site M) :=
  avg (fun X : Fiber h x => g X.val)

lemma translated (h : Fits M n) (g : Big n → ℝ) (x : Site M) (v : Big n) :
    reduce h (fun X => g (X+v)) x = reduce h g (x+proj h v) :=
  avg_equiv (shift h x v) _ _ (fun _ => rfl)

lemma jensen (h : Fits M n) (g : Big n → ℝ) :
    copies h * (∑ x, (reduce h g x)^2) ≤ ∑ X, (g X)^2 := by
  rw [sum_fibers h, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have p := sum_nonneg (s := univ) (fun X (_ : X ∈ (univ : Finset (Fiber h x))) =>
    sq_nonneg (g X.val - reduce h g x))
  have b : ∑ X : Fiber h x, g X.val = copies h * reduce h g x := by
    rw [reduce, avg, equal_size, mul_inv_cancel_left₀ (copies_pos h).ne']
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, equal_size, b] at p
  linarith only [p]

lemma repeated (h : Fits M n) (g : Site M → ℝ) :
    (∑ X, g (proj h X)) = copies h * ∑ x, g x := by
  rw [sum_fibers h, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [show ∀ X : Fiber h x, proj h X.val = x from fun X => X.property,
    sum_const, card_univ, equal_size, nsmul_eq_mul]
end YMCS.Descent
