import MarkedUniform

/-! Center each field at its own torus expectation. The resulting multi-point
quantity has no reference side. Only a one-point difference sees the reference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}

variable {N : Shape} {β : ℝ}

def prodMean (β : ℝ) (k : ℤ) (f : Fin n → Field N → ℂ) :=
  expectation β k (fun U => ∏ i, f i U)

lemma add_const (f : Fin n → Field N → ℂ) (hf : ∀ i, Continuous (f i))
    (v : Fin n → ℂ) (β : ℝ) (k : ℤ) :
    prodMean β k (fun i U => f i U - v i) =
      assemble 1 (fun s => prodMean β k (f ∘ slots s)) v := by
  let D (s : Finset (Fin n)) := ∏ i ∈ univ \ s, -v i
  let W (s : Finset (Fin n)) (U : Field N) := density β k U * ∏ j, f (slots s j) U
  have hi (s : Finset (Fin n)) (_ : s ∈ (univ : Finset (Fin n)).powerset) :
      Integrable (fun U => W s U * D s) (prior N) :=
    (Continuous.integrable_of_hasCompactSupport ((density_continuous _ _).mul
      (continuous_finsetProd _ fun _ _ => hf _)) (.of_compactSpace _)).mul_const _
  have q (U : Field N) : density β k U * ∏ i, (f i U - v i) =
      ∑ s ∈ (univ : Finset (Fin n)).powerset, W s U * D s := by
    simp only [sub_eq_add_neg,Finset.prod_add,Finset.mul_sum,← mul_assoc]
    exact sum_congr rfl fun s _ => by rw [slots_prod s (fun i => f i U)]
  simp only [prodMean,expectation,assemble,q,Complex.ofReal_one,one_pow,mul_one]
  rw [integral_finsetSum _ hi,Finset.sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_mul_const,mul_div_right_comm]
  rfl

def target (β : ℝ) (k : ℤ) (p : Label) (x : Site N) :=
  expectation β k (fun U => Y β U x p)

def localQ (a β : ℝ) (k : ℤ) (p : Label) (x : Site N) (U : Field N) :=
  (Y β U x p - target β k p x)/(a:ℂ)^3

def single (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) (x : Site N) :=
  (target β k p x - center β k m p)/(a:ℂ)^3

lemma single_eq (a : ℝ) (m : ℕ+) (p : Label) (x : Site N) (hz : Z N β k ≠ 0) :
    expectation β k (Q a β k m p x) = single a β k m p x := by
  have hy : Integrable (fun U : Field N => density β k U * Y β U x p) (prior N) :=
    ((density_continuous _ _).mul (Y_continuous β x _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [expectation,Q,← mul_div_assoc,mul_sub]
  rw [integral_div, integral_sub hy ((density_integrable _ _).mul_const _),
    integral_mul_const,show (∫ U, density β k U ∂prior N) = Z N β k from rfl,
    div_right_comm,sub_div,mul_div_cancel_left₀ _ hz]
  rfl

def localRead (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :=
  prodMean (beta 1 o.grid.a) k
    (fun j => localQ o.grid.a (beta 1 o.grid.a) k (p j) (o.node j))

def diffRead (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) (j : Fin n) :=
  single o.grid.a (beta 1 o.grid.a) k o.grid.ref (p j) (o.node j)

def subObs (o : Observation 1 n) {m : ℕ} (e : Fin m ↪ Fin n) : Observation 1 m :=
  ⟨o.grid,o.node ∘ e,o.turns ∘ e⟩

lemma sub_local (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :
    localRead k p o = assemble 1
      (fun s => reading 1 k (p ∘ slots s) (subObs o (slots s))) (diffRead k p o) := by
  let f := fun i => Q o.grid.a (beta 1 o.grid.a) k o.grid.ref (p i) (o.node i)
  have hf (i) : Continuous (f i) :=
    ((Y_continuous _ _ _).sub continuous_const).div_const _
  refine Eq.trans ?_ (add_const f hf (diffRead k p o) (beta 1 o.grid.a) k)
  unfold localRead
  apply congrArg (prodMean (N := o.grid.sides) (n := n) (beta 1 o.grid.a) k)
  funext i U
  simp only [f,localQ,Q,diffRead,single,← sub_div,sub_sub_sub_cancel_right]

lemma sub_reading (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :
    reading 1 k p o = assemble 1
      (fun s => localRead k (p ∘ slots s) (subObs o (slots s))) (fun i => -diffRead k p o i) := by
  let f := fun i => localQ o.grid.a (beta 1 o.grid.a) k (p i) (o.node i)
  have hf (i) : Continuous (f i) :=
    ((Y_continuous _ _ _).sub continuous_const).div_const _
  refine Eq.trans ?_ (add_const f hf (fun i => -diffRead k p o i) (beta 1 o.grid.a) k)
  change prodMean (beta 1 o.grid.a) k (fun i => Q o.grid.a (beta 1 o.grid.a) k o.grid.ref (p i) (o.node i)) = _
  apply congrArg (prodMean (N := o.grid.sides) (n := n) (beta 1 o.grid.a) k)
  funext i U
  simp only [f,localQ,Q,diffRead,single,sub_neg_eq_add,← add_div,sub_add_sub_cancel]

end YMCS.Marked
end
