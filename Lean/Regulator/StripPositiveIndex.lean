import StripFrame
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Live (x : I → ℝ) := {i : I // 0 < x i}
omit [DecidableEq I] in
lemma omit_zero (x : I → ℝ) (n : ∀ i, 0 ≤ x i) (f : I → ℝ)
    (z : ∀ i, x i = 0 → f i = 0) : ∑ i, f i = ∑ i : Live x, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < x i) f]
  rw [show (∑ i : {i // ¬0 < x i}, f i) = 0 by
      exact sum_eq_zero fun i _ => z i ((n i).antisymm' (not_lt.mp i.property)),add_zero]

omit [Fintype I] [DecidableEq I] in
lemma sub_bessel {v w : I → ℝ} {L : I → I → ℝ} (a : Bessel L) :
    Bessel (fun (i : Live v) (j : Live w) => L i j) := by
  have sub {x : I → ℝ} (y : I → ℝ) (f : Finset (Live x))
      (b : ∀ J : Finset I, ∑ j ∈ J, (y j)^2 ≤ 1) : ∑ j ∈ f, (y j)^2 ≤ 1 := by
    simpa using b (f.map (Function.Embedding.subtype (fun i => 0 < x i)))
  exact ⟨fun i j => a.nn i j,fun i f => sub (L i) f (a.rows _),
    fun j f => sub (fun i => L i j) f (a.cols _)⟩

variable {T : Mat I} (F : Frame T)
def Frame.logs (b : ℝ) (i : Live F.e) := b * log (F.e i)
lemma Frame.norm {s x b : ℝ} {k : ℕ} (h : 0 < k) (d : s*b = k)
    (w : (T^k).trace = ↑(exp (s*x))) : NormAt (F.logs b) s x := by
  rw [F.trace,Complex.ofReal_inj] at w
  have c : ∑ i : Live F.e, exp (s*F.logs b i) = exp (s*x) := by
    rw [← w,omit_zero F.e F.nn _ (fun i hi => by rw [hi,zero_pow h.ne'])]
    refine sum_congr rfl fun i _ => ?_
    rw [Frame.logs,← mul_assoc,d,exp_nat_mul,exp_log i.property]
  unfold NormAt
  rw [← c]
  exact hasSum_fintype _

end Cut
end
end YMCS.StripPrice
