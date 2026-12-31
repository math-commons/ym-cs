import JetWordPrice

/-!
# Uniform price of an owner word with the Taylor weight
The Gaussian triple having the largest coordinate controls every high
slot in one letter. The exponent left after summing all word lengths
is at most one eighth of the squared size of that triple.
-/
set_option autoImplicit false
noncomputable section
open Finset Real MeasureTheory
namespace YMCS.Curvature.WordBound
open Monomials Majorant OrderedExp CountWords

variable {ι α E : Type} [LinearOrder ι] [MeasurableSpace E] [Countable ι]
  {D : Data ι α E ℂ} (T : Test D)

def order (p : α → ℕ) (w : Word α) := ∑ i, p (w.2 i)

def weight (p : α → ℕ) (b : ℝ) (d : ℕ) (w : Word α) :=
  b^min d (order p w)

omit [Countable ι] in
include T in
lemma length_le (w : Word α) : w.1 + 1 ≤ order D.degree w := by
  simpa [order] using sum_le_sum (s:=univ) (fun i _ => T.pos (w.2 i))

omit [Countable ι] in
include T in
lemma slot (e : ι) (a : α) (x : E) :
    4^(D.S a).card * D.factor e a (D.Q x) ≤
    T.v a * ((D.s*T.u*D.Q x)^D.degree a * D.Q x^2) :=
  Majorant.slot T a e x (le_refl _)

omit [Countable ι] in
include T in
lemma block (e : ι) (w : Word α) (x : E) :
    (∏ i, (4:ℝ)^(D.S (w.2 i)).card) * (∏ i, D.factor e (w.2 i) (D.Q x)) ≤
      (∏ i, T.v (w.2 i)) * ((D.s*T.u*D.Q x)^order D.degree w * (D.Q x^2)^(w.1+1)) := by
  rw [← prod_mul_distrib]
  refine (prod_le_prod (fun i _ => mul_nonneg (by positivity)
    (D.factor_nn _ _ (D.Qnn x))) (fun i _ => slot T e (w.2 i) x)).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum]
  rfl

def cost (D : Data ι α E ℂ) (b : ℝ) (d : ℕ) (x : E) (k : ι × Word α) :=
  weight D.degree b d k.2 * D.raw k.1 k.2 (D.Q x) * 4^(D.lists.S k).card

variable {b u z : ℝ} {d : ℕ}

include T in
theorem charge (hd : 1 ≤ d) (hb : 1 ≤ b) (eq : b*(D.s*T.u) = u)
    (hz : T.z ≤ z) (uz : 4*loss d*u ≤ z) (z1 : z ≤ 1)
    (x : E) {root : ι} (k : ι × Word α) (hk : ok D.S root k) :
    cost D b d x k ≤ ListRow.mass T.v (letters k) * tariff u z (D.Q x) k.2.1 := by
  have hn := D.Qnn x
  have hr := mul_nonneg D.pos.le T.hu
  have hu := eq ▸ mul_nonneg (zero_le_one.trans hb) hr
  have t := cap hd (length_le T k.2) hu uz z1 (T.unit _ ⟨x,rfl⟩) hr
    ((mul_le_mul_of_nonneg_left (D.top x) hr).trans (T.cap.trans hz)) eq
  have he : k.1 ∈ univ.biUnion (fun j => D.S (k.2.2 j)) :=
    mem_biUnion.mpr ⟨0,mem_univ _,hk.1 _ (List.mem_ofFn.mpr ⟨0,rfl⟩)⟩
  have sc : (4:ℝ)^(D.lists.S k).card ≤ ∏ i, (4:ℝ)^(D.S (k.2.2 i)).card := by
    rw [prod_pow_eq_pow_sum,show D.lists.S k = univ.biUnion (fun j => D.S (k.2.2 j))
      from insert_eq_of_mem he]
    exact pow_le_pow_right₀ (by norm_num) card_biUnion_le
  have v := prod_nonneg (s:=univ) (fun i _ => T.hv (k.2.2 i))
  have b0 := zero_le_one.trans hb
  rw [cost,Data.raw,weight,mass_eq,tariff]
  refine (mul_le_mul_of_nonneg_left sc (mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (prod_nonneg fun _ _ => D.factor_nn _ _ hn)))).trans ?_
  have i := block T k.1 k.2 x
  have l := mul_le_mul_of_nonneg_left i (show 0 ≤ b^min d (order D.degree k.2) *
    (((k.2.1+1).factorial : ℝ)⁻¹) by positivity)
  have g := mul_le_mul_of_nonneg_left t (show 0 ≤ (∏ i, T.v (k.2.2 i)) *
    ((D.Q x^2)^(k.2.1+1)) * (((k.2.1+1).factorial : ℝ)⁻¹) by positivity)
  refine le_trans (le_of_eq ?_) (l.trans (le_trans (le_of_eq ?_) (g.trans_eq ?_)))
  · ring
  · ring
  · rw [pow_succ (D.Q x^2), mul_pow]
    ring

end YMCS.Curvature.WordBound
end
