import CloverInversion

/-! The two signs of the level are conjugate for every finite label list.
Full inversion implements the conjugation geometrically. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Matrix WilsonFree Half
open scoped ComplexConjugate
namespace Reversal

theorem moment_neg (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Fin n → Label) (x : Fin n → Site N) :
    star (moment a β k m p x) = moment a β (-k) m p x := by
  unfold moment
  rw [conjugate_expectation]
  simp only [star_prod,Q_star]

lemma Q_pull (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) (x : Site N) (U : Field N) :
    Q a β (-k) m p x (pull U) = Q a β k m p (rev x) U := by
  have z : center β (-k) m p = center β k m p := target_neg β k p (0 : Site (cube m))
  rw [Q,Q,Y_rev,z]

theorem inverted (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Fin n → Label) (x : Fin n → Site N) :
    star (moment a β k m p x) = moment a β k m p (fun i => rev (x i)) := by
  have h : Continuous (fun U => ∏ i, Q a β (-k) m (p i) (x i) U) :=
    continuous_finsetProd _ fun i _ =>
      ((Y_continuous β (x i) (p i)).sub continuous_const).div_const _
  rw [moment_neg]
  unfold moment
  rw [same_expectation law (fun U => density_rev U β k) _ h]
  simp only [Q_pull]

theorem pair_reality (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) (x : Fin 2 → Site N) :
    star (moment a β k m (fun _ => p) x) = moment a β k m (fun _ => p) x := by
  let v := x 0 + x 1 + (fun i => (1 : ZMod (N i).val))
  have e : rev (x 0) + v = x 1 := by
    funext j
    simp only [rev,Pi.add_apply,v]
    abel
  have d : rev (x 1) + v = x 0 := by
    funext j
    simp only [rev,Pi.add_apply,v]
    abel
  rw [inverted,moment_shift v a β k m _ (fun i => rev (x i))]
  simp only [moment,Fin.prod_univ_two,e,d]
  exact congrArg (expectation β k) (funext fun U => mul_comm _ _)

theorem reading_neg (g : ℝ) (k : ℤ) (p : Fin n → Label) (o : Observation R n) :
    reading g (-k) p o = star (reading g k p o) :=
  (moment_neg _ _ _ _ _ _).symm

theorem limit_neg (hg : 0 < g) (hR : 0 < R) (h : FixedTorusLimit g k R) :
    FixedTorusLimit g (-k) R := by
  refine (Descent.fixed_iff_fields _ hR hg).mpr fun n p => ?_
  obtain ⟨F,a,b⟩ := h.2.2 n p
  refine ⟨fun X => star (F X),a.star,fun X hX => ⟨(b X hX).1,?_⟩⟩
  exact (b X hX).2.star.congr fun o => (reading_neg g k p o).symm

theorem level_abs (k : ℤ) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔ FixedTorusLimit 1 (k.natAbs : ℤ) 1 := by
  rw [fixed_iff_unit k hg hR,Int.natCast_natAbs]
  rcases le_total 0 k with p|p
  · rw [abs_of_nonneg p]
  rw [abs_of_nonpos p]
  exact ⟨limit_neg one_pos one_pos,fun u => by simpa using limit_neg one_pos one_pos u⟩

end Reversal

end YMCS.Marked
end
