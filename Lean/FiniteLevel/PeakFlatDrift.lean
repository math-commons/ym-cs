import PeakFlatModulus
/-!
# Accumulation of a small one-step drift through the ordered means
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]

lemma drift_iter (U : Field M) (y : Uniform M) (i : Axis) (e : ‖direct U i y-y‖ ≤ b)
    (n : ℕ) : ‖Shift.iterate (direct U i) n y-y‖ ≤ n*b := by
  induction n with
  | zero => simp [Shift.iterate]
  | succ n ih =>
    let J := direct U i
    change ‖J (Shift.iterate J n y) - y‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (J y) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact (add_le_add ih e).trans_eq (by push_cast; ring)

lemma drift_mean (hn : 0 < n) (hb : 0 ≤ b) (U : Field M) (y : Uniform M)
    (i : Axis) (e : ‖direct U i y-y‖ ≤ b) :
    ‖Shift.mean (direct U i) n y-y‖ ≤ n*b := by
  have z := average hn (fun k => Shift.iterate (direct U i) k y - y) (b:=n*b)
    (fun k hk => (drift_iter U y i e k).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hk.le) hb))
  have np : (n:ℝ) ≠ 0 := by positivity
  rw [mean_apply]
  rw [sum_sub_distrib,smul_sub,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,inv_mul_cancel₀ np,one_smul] at z
  exact z

theorem drift_box (hn : 0 < n) (hb : 0 ≤ b) (U : Field M) (y : Uniform M)
    (e : ∀ i, ‖direct U i y-y‖ ≤ b) :
    ‖box (direct U) n y-y‖ ≤ 3*(n*b) := by
  have a (z : List Axis) :
      ‖sweep (direct U) n z y-y‖ ≤ z.length*(n*b) := by
    induction z with
    | nil => simp [sweep]
    | cons i z ih =>
      let J := Shift.mean (direct U i) n
      let B := sweep (direct U) n z
      change ‖J (B y)-y‖ ≤ _
      refine (norm_sub_le_norm_sub_add_norm_sub _ (J y) _).trans ?_
      rw [← map_sub,List.length_cons]
      refine (add_le_add ((mean_short (direct U i) hn _).trans ih)
        (drift_mean hn hb U y i (e i))).trans_eq ?_
      push_cast
      ring
  simpa [box,Axis] using a univ.toList

#print axioms drift_box

end YMCS.Peak.Lattice
