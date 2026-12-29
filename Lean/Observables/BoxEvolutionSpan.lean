import BoxClockNorm

/-!
# Time translation on the algebraic span respects cancellations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}
variable {ι : Type} [Fintype ι] {s : ι → ℕ}
open scoped InnerProductSpace
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped NNReal
variable {φ : StateWord → E}

lemma advance_zero (x : StateWord) : advance x 0 = x := by
  cases x
  simp [advance,move_zero]

lemma advance_add (x : StateWord) (s t : ℝ≥0) :
    advance (advance x s) t = advance x (s+t) := by
  cases x
  simp [advance,move_add]

lemma kernel_time (l : ℕ) (x y : StateWord) (s t : ℝ≥0) :
    kernel l (advance x s) (advance y t) = kernel l (advance x (s+t)) y := by
  have h := plane_translate l (pair_inj (x.upper.move_upper _ s.2)
    (y.upper.move_upper _ t.2)) (clock t)
  erw [balance,show (t:ℝ)-(t:ℝ)=0 from sub_self _,move_zero] at h
  exact congrArg (sign y.data * ·) h

def combine (φ : StateWord → E) (t : ℝ≥0) : Combinations →ₗ[ℂ] E :=
  Finsupp.linearCombination ℂ (fun x => φ (advance x t))

lemma combine_zero (φ : StateWord → E) :
    combine φ 0 = Finsupp.linearCombination ℂ φ := by simp [combine,advance_zero]

lemma symmetric_span (h : Realizes l φ) (s t : ℝ≥0) (a b : Combinations) :
    ⟪combine φ s a,combine φ t b⟫_ℂ = ⟪combine φ 0 a,combine φ (t+s) b⟫_ℂ := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add x c a _ _ ih =>
    rw [map_add,map_add,inner_add_left,inner_add_left,ih]
    congr 1
    clear ih
    induction b using Finsupp.induction with
    | zero => simp
    | single_add y d b _ _ j =>
      rw [map_add,map_add,inner_add_right,inner_add_right,j]
      congr 1
      simp only [combine,Finsupp.linearCombination_single,inner_smul_left,inner_smul_right,
        h.inner,advance_zero,kernel_time l y x t s]

lemma span_bound (h : Realizes l φ) (z : Scalar l r) (a : Combinations) :
    ∃ C : ℝ, ∀ t, ‖combine φ t a‖ ≤ C := by
  induction a using Finsupp.induction with
  | zero => exact ⟨0,by simp⟩
  | single_add x c a _ _ ih =>
    obtain ⟨C,p⟩ := ih
    refine ⟨‖c‖ * ‖φ x‖ + C,fun t => ?_⟩
    rw [map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (p t))
    rw [combine,Finsupp.linearCombination_single,norm_smul]
    exact mul_le_mul_of_nonneg_left (h.contract z x t) (norm_nonneg _)


lemma contraction (h : Realizes l φ) (z : Scalar l r) (a : Combinations) (t : ℝ≥0) :
    ‖combine φ t a‖ ≤ ‖combine φ 0 a‖ := by
  obtain ⟨C,p⟩ := span_bound h z a
  let g := fun s => ‖combine φ s a‖
  have w (s) : 2*g s ≤ g 0 + g (s+s) := by
    have v := norm_inner_le_norm (𝕜:=ℂ) (combine φ 0 a) (combine φ (s+s) a)
    rw [← symmetric_span h s s a a,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at v
    change g s ^ 2 ≤ g 0 * g (s+s) at v
    have q := sq_nonneg (g 0 - g (s+s))
    have i : 0 ≤ g 0 := norm_nonneg _
    have j : 0 ≤ g (s+s) := norm_nonneg _
    apply le_of_sq_le_sq _ (by linarith)
    nlinarith
  by_contra! e
  have b (n : ℕ) (s) : 2^n * (g s - g 0) ≤ C - g 0 := by
    induction n generalizing s with
    | zero => simpa [g] using p s
    | succ n ih =>
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (by linarith [w s] :
        2 * (g s - g 0) ≤ g (s+s) - g 0) (by positivity)).trans (ih _)
  have k : 0 < g t - g 0 := sub_pos.mpr e
  obtain ⟨n,q⟩ := pow_unbounded_of_one_lt ((C-g 0)/(g t-g 0)) (by norm_num : (1:ℝ)<2)
  exact (not_lt.mpr (b n t)) ((div_lt_iff₀ k).mp q)

#print axioms advance_zero
#print axioms advance_add
#print axioms kernel_time
#print axioms combine_zero
#print axioms symmetric_span
#print axioms span_bound
#print axioms contraction

end YMCS.Marked.InfiniteBox
