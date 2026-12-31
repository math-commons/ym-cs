import JetPinSeries
/-!
# Locality of a two-coordinate measurement

Form the even part before taking the difference between the two
polarization probes. Each surviving letter hits both sites.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type}

variable (V : Input ι α Colour.Triple ℂ) (P : Parameters) (v : α → ℂ)
    (take : α → Prop)

def chunk (X : ι → Colour.Triple) (a : α) :=
  if take a then (letter V P v X a + letter V P v (-X) a)/2 else 0

def contrast (i j : Pin ι) (r : ℝ) (a : α) :=
  chunk V P v take (r • probeAt i j 1) a - chunk V P v take (r • probeAt i j (-1)) a

lemma chunk_agree (X Y : ι → Colour.Triple) (a : α)
    (e : ∀ i ∈ V.S a, X i = Y i) :
    chunk V P v take X a = chunk V P v take Y a := by
  have f (x y : ι → Colour.Triple) (h : ∀ i ∈ V.S a, x i = y i) :
      letter V P v x a = letter V P v y a := by
    have q : (∏ j, V.coord a j (Input.clip P (x (V.loc a j)))) =
        ∏ j, V.coord a j (Input.clip P (y (V.loc a j))) := by
      refine prod_congr rfl (fun j _ => ?_)
      rw [h _ (V.incl a j)]
    rw [letter,letter,Input.term,Input.term,q]
  rw [chunk,chunk,f X Y e,f (-X) (-Y) (fun i u => congrArg Neg.neg (e i u))]

lemma both_hit (i j : Pin ι) (r : ℝ) (a : α) (h : contrast V P v take i j r a ≠ 0) :
    i.1 ∈ V.S a ∧ j.1 ∈ V.S a := by
  rw [contrast,sub_ne_zero] at h
  constructor
  · by_contra n
    apply h
    have e (Y : ι → Colour.Triple) : chunk V P v take Y a = chunk V P v take (-Y) a := by
      simp only [chunk,neg_neg,add_comm]
    rw [e (r • probeAt i j 1)]
    apply chunk_agree
    intro x hx
    have d : x ≠ i.1 := by rintro rfl; exact n hx
    simp [probeAt,spoke,d]
  by_contra n
  apply h
  apply chunk_agree
  intro x hx
  have d : x ≠ j.1 := by rintro rfl; exact n hx
  simp [probeAt,spoke,d]

variable {D : ℕ} (degree : ∀ a, take a → D ≤ V.p a) {y : ℝ} (hy : 0 ≤ y)
include degree hy

lemma chunk_cost (a : α) (pay : ‖v a‖ * y ≤ 1)
    {X : ι → Colour.Triple} {S : Finset ι} (h : pulse S X) :
    ‖chunk V P v take X a‖ * y ≤ V.charge P a * (P.t/P.r)^D := by
  have f (Y : ι → Colour.Triple) (k : pulse S Y) (b : take a) :
      ‖letter V P v Y a‖ * y ≤ V.charge P a * (P.t/P.r)^D := by
    have q := price V P (fun z => v z * (y:ℂ)) Y k a (degree a b)
      (by simpa [norm_mul,abs_of_nonneg hy] using pay)
    simpa [letter,norm_mul,abs_of_nonneg hy,mul_right_comm] using q
  rw [chunk]
  split
  · rename_i b
    rw [norm_div,Complex.norm_ofNat]
    have q := mul_le_mul_of_nonneg_right (norm_add_le (letter V P v X a)
      (letter V P v (-X) a)) hy
    linarith only [q,f X h b,f (-X) (pulse.neg X h) b]
  rw [norm_zero,zero_mul]
  exact mul_nonneg (V.charge_nn P a) (pow_nonneg (div_pos P.tp P.rp).le _)

lemma both_cost (a : α) (pay : ‖v a‖ * y ≤ 1)
    (i j : Pin ι) {r : ℝ} (hr : |r| ≤ 1) :
    ‖contrast V P v take i j r a‖ * y ≤ 2 * V.charge P a * (P.t/P.r)^D := by
  have f (w) (hw : |w| ≤ 1) := chunk_cost V P v take degree hy a pay
    (small_pulse _ (probe_pulse i j hw) hr)
  rw [contrast]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hy).trans ?_
  rw [add_mul]
  exact (add_le_add (f 1 (by norm_num)) (f (-1) (by norm_num))).trans_eq (by ring)

#print axioms both_hit
#print axioms both_cost
end YMCS.Curvature.Jet.Sparse
end
