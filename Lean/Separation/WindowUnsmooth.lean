import WindowSum
/-! Passing back to sharp dates. Time smearing need not survive in the conclusion. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked

variable {N : Shape} {β : ℝ} {l r n : ℕ} {R h : ℤ} {ι : Type}
    {K : ℤ → ι → ι → ℂ}

variable {m : ℕ} {F : ι → Fin m → Field N → ℂ}
    {f : ℕ → ℝ} {B ε : ℝ} {P Q : ℂ}

lemma near_sum (G : Fin m → Fin m → ℂ) (a : ∀ x y, ‖P-G x y‖ ≤ ε) :
    ‖(m:ℂ)^2*P - ∑ x, ∑ y, G x y‖ ≤ (m:ℝ)^2*ε := by
  have q : (m:ℂ)^2 * P = ∑ _ : Fin m, ∑ _ : Fin m, P := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [q,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have t := sum_le_sum (s:=univ) fun (x : Fin m) _ =>
    (norm_sum_le univ _).trans (sum_le_sum (fun y _ => a x y))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  exact t.trans_eq (by ring)

lemma remove_mean {X Y : ℂ} (g : 0 < m) (d : 1 ≤ n)
    (x : ‖(m:ℂ)^2*P-X‖ ≤ (m:ℝ)^2*ε) (y : ‖(m:ℂ)^2*Q-Y‖ ≤ (m:ℝ)^2*ε)
    (w : (n:ℝ) * ‖X-Y‖ ≤ 2*((m:ℝ)^2*B)) :
    ‖P-Q‖ ≤ 2*ε+2*B/n := by
  have a : (0:ℝ) < n := by exact_mod_cast d
  have z : ‖X-Y‖ ≤ 2*((m:ℝ)^2*B)/n :=
    (le_div_iff₀ a).mpr ((mul_comm _ _).trans_le w)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(m:ℝ)^2 by positivity)
  rw [show (m:ℝ)^2 * ‖P-Q‖ = ‖(m:ℂ)^2*P-(m:ℂ)^2*Q‖ by
    rw [← mul_sub,norm_mul,norm_pow,Complex.norm_natCast]]
  have tri (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  refine (tri _ X _).trans ?_
  have t := (tri X Y ((m:ℂ)^2*Q)).trans (add_le_add z
    ((norm_sub_rev _ _).trans_le y))
  exact (add_le_add x t).trans_eq (by ring)

theorem Smear.sharp [Fintype ι] (w : Smear β l F R r f B)
    (a : EvenBox N) (b : 1 ≤ β) (u : XJ.Cut N r)
    (g : 0 < m) (d : 1 ≤ n) (t : (n:ℤ) * |h| ≤ R) (i j : ι)
    (p : ∀ x y, ‖P - entry β l F h i j x y‖ ≤ ε)
    (q : ∀ x y, ‖Q - entry β l F 0 i j x y‖ ≤ ε) :
    ‖P-Q‖ ≤ 2*ε+2*B/n := by
  have e := w.move a b u d t i j
  rw [expand w.cont,expand w.cont] at e
  exact remove_mean g d (near_sum _ p) (near_sum _ q) e

#print axioms near_sum
#print axioms remove_mean
#print axioms Smear.sharp

end YMCS.Torus.WilsonLoop.Time.Separation

