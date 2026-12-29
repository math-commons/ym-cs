import CloverLevel

/-! A real one-point problem and intrinsic products of order at least two.
This statement gives necessity as well as sufficiency for the original target. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}

open Cyclic Reversal

def firstReal (k : ℤ) (r : Mesh 1) : ℝ :=
  ((target (beta 1 r.a) k (diag 0) (0 : Site r.sides)).re -
    (center (beta 1 r.a) k r.ref (diag 0)).re) / r.a^3

theorem first_real (k : ℤ) (r : Mesh 1) :
    (firstReal k r : ℂ) = oneDiag k 0 r := by
  have d : (↑(center (beta 1 r.a) k r.ref (diag 0)).re : ℂ) = center (beta 1 r.a) k r.ref (diag 0) :=
    Complex.conj_eq_iff_re.mp (target_real _ k (diag 0) (0 : Site (cube r.ref)))
  rw [firstReal,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_sub,d,
    Complex.conj_eq_iff_re.mp (target_real (beta 1 r.a) k (diag 0) (0 : Site r.sides))]
  rfl

def FirstEstimate (k : ℤ) :=
  ∀ L ∈ sizes, ∃ z : ℝ, Tendsto (firstReal k) (approach thermalNode L) (𝓝 z)

theorem real_iff (k : ℤ) : AtOrigin k 0 ↔ FirstEstimate k := by
  constructor
  · intro h L a
    obtain ⟨z,v⟩ := h L a
    refine ⟨z.re,(Complex.continuous_re.continuousAt.tendsto.comp v).congr fun r => ?_⟩
    simp only [Function.comp_apply,← first_real,Complex.ofReal_re]
  intro h L a
  obtain ⟨z,v⟩ := h L a
  exact ⟨(z:ℂ),v.ofReal.congr (first_real k)⟩

lemma grid_nz (k : ℤ) (r : Mesh 1) : Z r.sides (beta 1 r.a) k ≠ 0 := by
  have b : 0 < beta 1 r.a := by have := r.pos; unfold beta; positivity
  have q := (positive_trace k _ r.counts _ b).2
  intro e
  rw [e,Complex.zero_re] at q
  exact lt_irrefl _ q

theorem local_empty (k : ℤ) (p : Fin 0 → Label) (o : Observation 1 0) :
    localRead k p o = 1 := by
  simp only [localRead,prodMean,expectation,Finset.univ_eq_empty,prod_empty,mul_one]
  exact div_self (grid_nz k o.grid)

lemma localQ_zero (a : ℝ) (p : Label) (x : Site N) (h : Z N β k ≠ 0) :
    expectation β k (localQ a β k p x) = 0 := by
  have hy : Integrable (fun U : Field N => density β k U * Y β U x p) (prior N) :=
    ((density_continuous _ _).mul (Y_continuous β x _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [expectation,localQ,← mul_div_assoc,mul_sub]
  rw [integral_div,integral_sub hy ((density_integrable _ _).mul_const _),
    integral_mul_const,show (∫ U, density β k U ∂prior N) = Z N β k from rfl,
    div_right_comm,sub_div,mul_div_cancel_left₀ _ h]
  exact (congrArg (fun z => z/(a:ℂ)^3) (sub_self (target β k p x))).trans (zero_div _)

theorem local_one (k : ℤ) (p : Fin 1 → Label) (o : Observation 1 1) :
    localRead k p o = 0 := by
  simp only [localRead,prodMean,Fintype.prod_unique]
  exact localQ_zero _ _ _ (grid_nz k o.grid)

def SeparatedProducts (k : ℤ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, Settles (localRead k p)

lemma high_iff (k : ℤ) :
    (∀ n (p : Fin n → Label), Settles (localRead k p)) ↔ SeparatedProducts k := by
  refine ⟨fun h n _ => h n,?_⟩
  intro h n p
  rcases n with _|(_|n)
  · exact fun _ _ => ⟨1,tendsto_const_nhds.congr fun o => (local_empty k p o).symm⟩
  · exact fun _ _ => ⟨0,tendsto_const_nhds.congr fun o => (local_one k p o).symm⟩
  exact h _ (by omega) p

theorem clover_criterion (k : ℤ) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔ FirstEstimate k ∧ SeparatedProducts k := by
  rw [first_criterion k hg hR,real_iff,high_iff]

theorem reduced_abs (k : ℤ) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔ FirstEstimate (k.natAbs:ℤ) ∧ SeparatedProducts (k.natAbs:ℤ) := by
  rw [level_abs k hg hR,clover_criterion _ one_pos one_pos]

end YMCS.Marked
end
