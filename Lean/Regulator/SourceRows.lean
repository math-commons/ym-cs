import CountableRows
import PhysicalScalar

/-!
A countable alphabet of complex coefficients at output identity. A
single Boolean distinguishes source terms. No algebra-valued estimates
are inputs to this calculation.
-/

namespace YMCS.SourceRows
open Counters Coefficients ThreeTerms Vertices Monomials Finset MeasureTheory
open CountableRows AddMonoidAlgebra
attribute [local instance] ArrayLog.meas ArrayLog.borelSpace

noncomputable section

variable {ι α E : Type*} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E]
  (V : Input ι α E ℂ) (P : Parameters) (src : α → Bool)

def cost (P : Parameters) (q : ℝ) := P.C*q*(P.t/P.r)^2

structure Test (q : ℝ) : Prop where
  row : Row V P
  order : ∀ a, src a = true → 2 ≤ V.d a ∧ V.d a = V.p a
  large : 1 ≤ q
  cap : P.C*(P.δ/P.r) + cost P q ≤ 1/4
  tiny : P.C*(P.t/P.r) + cost P q ≤ 1/524288
  unit : P.u = P.t

variable [W : Weight (Counter 2)]

def mark (a : α) : Counter 2 := if src a then one else 0

def marked : Input ι α E R where
  S := V.S
  p := V.p
  pos := V.pos
  d := V.d
  extra := V.extra
  loc := V.loc
  incl := V.incl
  coord := V.coord
  meas := V.meas
  odd := V.odd
  unit := V.unit
  coeff a := single (mark src a) (V.coeff a)

variable {V P src} {q : ℝ} (H : Test V P src q)
  (hw : W.w one = q)

omit [BorelSpace E] in
include H hw in
theorem summed : FamilyBound (marked V src) P := by
  have s := (fixed V P H.row).mul_left q
  have tp := P.tp
  have dp := tp.trans_le P.td
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun a => ?_) s
  change P.t ^ V.p a * ‖single (mark src a) (V.coeff a)‖ * (P.δ/P.t)^V.d a ≤ _
  have e : W.w (mark src a) ≤ q := by
    unfold mark
    split
    · exact hw.le
    · rw [W.unit]
      exact H.large
  rw [monomial]
  calc
    _ ≤ P.t ^ V.p a * (q * ‖V.coeff a‖) * (P.δ/P.t)^V.d a := by gcongr
    _ = _ := by ring

omit [LinearOrder ι] [Fintype ι] [BorelSpace E] in
theorem credit (V : Input ι α E ℂ) (P : Parameters) (src : α → Bool) (a : α) :
    P.t^V.p a * ‖(marked V src).coeff a‖ =
      V.charge P a * W.w (mark src a) * (P.t/P.r)^V.p a := by
  have rp := P.rp
  change P.t^V.p a * ‖single (mark src a) (V.coeff a)‖ = _
  rw [monomial,Input.charge,div_pow]
  field_simp

omit W in
theorem ball_ratio (P : Parameters) : P.t/P.r * (P.δ/P.t) ≤ 1 := by
  have tp := P.tp
  rw [show P.t/P.r * (P.δ/P.t) = P.δ/P.r by field_simp]
  have c := P.hc
  have d := P.tp.trans_le P.td
  have b := (div_le_iff₀ P.rp).mp P.ball
  exact (div_le_one P.rp).mpr (by nlinarith [P.rp])

def mix : Thermal.Mix ((marked V src).family P (summed H hw)) where
  h := P.t/P.r
  k := P.t/P.r
  b := cost P q
  C := P.C
  hh := div_nonneg P.tp.le P.rp.le
  hk := div_nonneg P.tp.le P.rp.le
  hb := mul_nonneg (mul_nonneg (zero_le_one.trans P.hc)
    (zero_le_one.trans H.large)) (sq_nonneg _)
  hc := P.hc
  cap := by
    change P.C*(P.t/P.r)*(P.δ/P.t) + cost P q ≤ _
    have tp := P.tp
    rw [mul_assoc, show (P.t/P.r)*(P.δ/P.t) = P.δ/P.r by field_simp]
    exact H.cap
  reg := ball_ratio P
  src := ball_ratio P
  small := H.tiny
  lower := fun _ => le_max_left _ _
  unit := by
    change P.t/P.u = 1
    rw [H.unit,div_self P.tp.ne']
  p := V.p
  weights := V.charge P
  sources := fun a => V.charge P a / P.C
  nn := V.charge_nn P
  pos := fun a => div_nonneg (V.charge_nn P a) (zero_le_one.trans P.hc)
  terms := by
    intro a
    have hc := zero_lt_one.trans_le P.hc
    by_cases h : src a = true
    · obtain ⟨hd,hp⟩ := H.order a h
      refine Or.inr ⟨hd,le_of_eq ?_⟩
      change P.t^V.p a * ‖(marked V src).coeff a‖ =
        V.charge P a / P.C * cost P q * (P.t/P.r)^(V.d a-2)
      rw [credit,mark,if_pos h,hw,cost,← hp]
      have e : (P.t/P.r)^V.d a = (P.t/P.r)^2*(P.t/P.r)^(V.d a-2) := by
        rw [← pow_add,Nat.add_sub_of_le hd]
      rw [e]
      field_simp
    · have d : V.d a ≤ V.p a + 2 := by rcases V.extra a with u|u <;> omega
      refine Or.inl ⟨⟨V.pos a,d⟩,le_of_eq ?_⟩
      change P.t^V.p a * ‖(marked V src).coeff a‖ = _
      rw [credit,mark,if_neg h,W.unit,mul_one]
  row := H.row
  second := by
    intro F i
    change (∑ a ∈ F with i ∈ V.S a,
      Real.exp (8*(V.S a).card)*(V.charge P a / P.C)) ≤ 1
    simp_rw [← mul_div_assoc]
    rw [← sum_div]
    exact (div_le_one (zero_lt_one.trans_le P.hc)).mpr (H.row F i)

def part (V : Input ι α E ℂ) (P : Parameters) (src : α → Bool) (i : Bool) (X : ι → E) :=
  ∑' a, if src a = i then V.term P X a else 0

omit [LinearOrder ι] [Fintype ι] [BorelSpace E] in
theorem read_one_term (V : Input ι α E ℂ) (P : Parameters)
    (src : α → Bool) (X : ι → E) (a : α) :
    let x := (marked V src).term P X a
    base x = (if src a = false then V.term P X a else 0) ∧
    first x = (if src a = true then V.term P X a else 0) ∧ rest x = 0 := by
  have hf (c : ℂ) : base (single 0 c) = c ∧ first (single 0 c) = 0 ∧ rest (single 0 c) = 0 := by
    simpa using (show base (single 0 c + single one 0 + single two 0) = c ∧
      first (single 0 c + single one 0 + single two 0) = 0 ∧
      rest (single 0 c + single one 0 + single two 0) = 0 from
      ⟨(read c 0 0).1,(read c 0 0).2.1,(read c 0 0).2.2.1⟩)
  have ht (c : ℂ) : base (single one c) = 0 ∧ first (single one c) = c ∧
      rest (single one c) = 0 := by
    simpa using (show base (single 0 0 + single one c + single two 0) = 0 ∧
      first (single 0 0 + single one c + single two 0) = c ∧
      rest (single 0 0 + single one c + single two 0) = 0 from
      ⟨(read 0 c 0).1,(read 0 c 0).2.1,(read 0 c 0).2.2.1⟩)
  cases h : src a <;>
    simp [Input.term,marked,mark,h,(hf _).1,(hf _).2.1,(hf _).2.2,
      (ht _).1,(ht _).2.1,(ht _).2.2] <;> exact Or.inl (Or.inl rfl)

include H hw in
theorem projection (X : ι → E) :
    let x := ((marked V src).family P (summed H hw)).sum univ X
    base x = part V P src false X ∧ first x = part V P src true X ∧
    total x = part V P src false X + part V P src true X := by
  let M := marked V src
  have sn := (terms M P (summed H hw) X).hasSum
  have l (L : R →ₗ[ℝ] ℂ) :
      L ((M.family P (summed H hw)).sum univ X) = ∑' a, L (M.term P X a) := by
    rw [full]
    exact (sn.map L L.continuous_of_finiteDimensional).tsum_eq.symm
  have b := l base
  have f := l first
  have r := l rest
  simp only [M,(read_one_term V P src X _).1,(read_one_term V P src X _).2.1,
    (read_one_term V P src X _).2.2,tsum_zero] at b f r
  exact ⟨b,f,by rw [total_add,b,f,r,add_zero]; rfl⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Countable α]

omit W in
include H in
theorem physical (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    {G : (ι → E) → ℝ} {F : (ι → E) → ℂ}
    (hg : ∀ X, part V P src false X = G X)
    (hf : ∀ X, part V P src true X = F X) :
    SourceMoment.Control (Conditioned.product μ (P.δ/P.t)) G F (Fintype.card ι) q := by
  letI w := ThreeTerms.weight q H.large
  have wt : w.w one = q := pow_one _
  have d := P.tp.trans_le P.td
  have t := P.tp
  have r := div_pos d t
  have a (X : ι → E) := projection H wt X
  refine SourceMoment.control H.large μ r dim G F _ (mix H wt) ?_
    (fun X => (a X).1.trans (hg X)) (fun X => (a X).2.1.trans (hf X)) ?_
  · intro x hx
    change Input.Q P x = _
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    rw [Input.Q,Input.clip,if_pos hx]
  · intro X
    exact (a X).2.2.trans (by rw [hg X,hf X])

/-- Give a series for the common exponent and one for the change,
including the values on the balls via the fixed clipping map. -/
structure Expansion (ι E : Type) [LinearOrder ι] [Fintype ι]
    [NormedAddCommGroup E] [MeasurableSpace E] (P : Parameters)
    (G : (ι → E) → ℝ) (F : (ι → E) → ℂ) (q : ℝ) where
  α : Type
  num : Countable α
  V : Input ι α E ℂ
  src : α → Bool
  good : Test V P src q
  common : ∀ X, part V P src false X = G X
  source : ∀ X, part V P src true X = F X

variable {ι' E' : Type} [LinearOrder ι'] [Fintype ι']
    [NormedAddCommGroup E'] [MeasurableSpace E'] [BorelSpace E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit W in
theorem use_expansion (μ : Measure E') [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E' = 3)
    {G : (ι' → E') → ℝ} {F : (ι' → E') → ℂ} (h : Expansion ι' E' P G F q) :
    SourceMoment.Control (Conditioned.product μ (P.δ/P.t)) G F (Fintype.card ι') q := by
  letI := h.num
  exact physical h.good μ dim h.common h.source

open SourceMoment

inductive Step (Δ B v C : ℝ) : Prop where
  | integral {ι E : Type} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
      [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
      (P : Parameters) (a n : ℝ) (ha : 0 < a)
      (G : (ι → E) → ℝ) (F U V T : (ι → E) → ℂ)
      (physical : Expansion ι E P G F (a*B))
      (empty : Expansion ι E P G U (a*B))
      (paired : Expansion ι E P G V (a*B))
      (fourth : Expansion ι E P G T (a*B))
      (same : ∀ x, (T x).re = (a*B)*((F x).re-((U x).re+(V x).re)/2))
      (count : (Fintype.card ι : ℝ) = n*(v*B^3))
      (budget : 5/2 * n ≤ C * a^2)
      (identity : let ν := Conditioned.product μ (P.δ/P.t)
                  |Δ| = |Real.log ‖Z ν G F‖ - (Real.log ‖Z ν G U‖ + Real.log ‖Z ν G V‖)/2|) :
      Step Δ B v C

omit W in
theorem increment {Δ B v C : ℝ} (s : Step Δ B v C) (hb : 0 < B) (hv : 0 ≤ v) :
    |Δ| ≤ C * (v*B^3) / B^2 := by
  cases s with
  | integral μ dim P a n ha G F U V T h u p t same count budget identity =>
    rw [identity]
    apply le_trans (PhysicalScalar.cancellation (mul_pos ha hb)
      (use_expansion μ dim h) (use_expansion μ dim u) (use_expansion μ dim p)
      (use_expansion μ dim t) same)
    rw [count,mul_pow,← mul_div_assoc,← mul_assoc]
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right budget (show 0 ≤ v*B^3 by positivity))
      (show 0 ≤ a^2*B^2 by positivity))
    exact le_of_eq (by field_simp)

end
end YMCS.SourceRows
