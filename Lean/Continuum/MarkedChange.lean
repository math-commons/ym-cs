import ScalingLimit

/-! Exact signed change of reference, with no estimate on absolute determinants. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}

def slots (s : Finset (Fin n)) : Fin (Fintype.card s) ↪ Fin n where
  toFun i := ((Fintype.equivFin s).symm i).val
  inj' _ _ e := (Fintype.equivFin s).symm.injective (Subtype.ext e)

lemma slots_prod (s : Finset (Fin n)) (q : Fin n → ℂ) :
    (∏ i ∈ s, q i) = ∏ j, q (slots s j) := by
  rw [Finset.prod_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  exact Fintype.prod_equiv (Fintype.equivFin s) _ _ fun i => by simp [slots]

def shift (b β : ℝ) (k : ℤ) (m l : ℕ+) (p : Label) :=
  (center β k m p - center β k l p) / (b:ℂ)^3

theorem shift_moment (b β : ℝ) (k : ℤ) (m l : ℕ+) (p : Label)
    (hz : Z (cube m) β k ≠ 0) :
    moment (N := cube m) b β k l (fun _ : Fin 1 => p) (fun _ => 0) =
      shift b β k m l p := by
  have hy : Integrable (fun U : Field (cube m) => density β k U * Y β U 0 p)
      (prior (cube m)) :=
    ((density_continuous _ _).mul (Y_continuous β 0 _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [moment,Fintype.prod_unique,expectation,Q,← mul_div_assoc,mul_sub]
  rw [integral_div, integral_sub hy ((density_integrable _ _).mul_const _),
    integral_mul_const,show (∫ U, density β k U ∂prior (cube m)) = Z (cube m) β k from rfl,
    div_right_comm,sub_div,mul_div_cancel_left₀ _ hz]
  rfl

def assemble (c : ℝ) (M : Finset (Fin n) → ℂ) (v : Fin n → ℂ) :=
  (∑ s ∈ (univ : Finset (Fin n)).powerset, M s * ∏ i ∈ univ \ s, -v i) *
    ((c:ℂ)^3)^n

theorem change_moment {N : Shape} (a β : ℝ) (k : ℤ) (m l : ℕ+)
    (p : Fin n → Label) (x : Fin n → Site N) (hc : 0 < c) :
    moment a β k m p x =
      assemble c
        (fun s => moment (a*c) β k l (p ∘ slots s) (x ∘ slots s))
        (fun i => shift (a*c) β k m l (p i)) := by
  let q (i : Fin n) := Q (a*c) β k l (p i) (x i)
  let d (i : Fin n) := -shift (a*c) β k m l (p i)
  have cc : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have id (U : Field N) (i : Fin n) : Q a β k m (p i) (x i) U =
      (q i U + d i) * (c:ℂ)^3 := by
    dsimp [q,d,Q,shift]
    rw [← sub_eq_add_neg,← sub_div,Complex.ofReal_mul,mul_pow,← div_div]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ cc)]
    congr 1
    ring
  let D (s : Finset (Fin n)) := ∏ i ∈ univ \ s, d i
  let W (s : Finset (Fin n)) (U : Field N) := density β k U * ∏ j, q (slots s j) U
  have hi (s : Finset (Fin n)) (_ : s ∈ (univ : Finset (Fin n)).powerset) :
      Integrable (fun U => W s U * D s) (prior N) :=
    (moment_integrable (a*c) β k l (p ∘ slots s) (x ∘ slots s)).mul_const _
  have fold (U : Field N) :
      density β k U * ∏ i, Q a β k m (p i) (x i) U =
        (∑ s ∈ (univ : Finset (Fin n)).powerset, W s U * D s) * ((c:ℂ)^3)^n := by
    simp only [id,Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin,
      Finset.prod_add,← mul_assoc,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun s _ => by
      rw [slots_prod s (fun i => q i U)]
  unfold moment expectation assemble
  simp_rw [fold]
  rw [integral_mul_const, integral_finsetSum _ hi, mul_div_right_comm,Finset.sum_div]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [integral_mul_const,mul_div_right_comm]
  rfl

theorem assemble_limit {ι : Type*} {u : Filter ι}
    {M : Finset (Fin n) → ι → ℂ} {v : Fin n → ι → ℂ}
    {A : Finset (Fin n) → ℂ} {B : Fin n → ℂ}
    {C : ι → ℝ} (hc : Tendsto C u (𝓝 c))
    (hm : ∀ s, Tendsto (M s) u (𝓝 (A s))) (hv : ∀ i, Tendsto (v i) u (𝓝 (B i))) :
    Tendsto (fun j => assemble (C j) (fun s => M s j) (fun i => v i j)) u
      (𝓝 (assemble c A B)) :=
  (tendsto_finsetSum _ fun s _ =>
    (hm s).mul (tendsto_finsetProd _ fun i _ => (hv i).neg)).mul ((hc.ofReal.pow 3).pow n)

end YMCS.Marked
end
