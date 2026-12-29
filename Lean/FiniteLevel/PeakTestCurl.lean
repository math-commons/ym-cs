import PeakCurrentUnits
/-!
# Every exact field in the compression test is a cyclic vacuum curl
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

lemma delta_neg (i : Axis) (v : Uniform M) : delta i (-v) = -delta i v := by
  funext x
  simp only [delta,jump,Pi.neg_apply]
  abel

lemma raw_cyclic (E : Axis → Uniform M) (i : Axis) :
    rawCurl 1 E i = delta (i+1) (E (i+2)) - delta (i+2) (E (i+1)) := by
  change rawCurl (blank M) E i = _
  simp only [rawCurl,Shift.curl,Shift.D,inv_one,one_smul,blank_at]
  rfl

theorem exactField.potential (p : exactField F) :
    ∃ E : Axis → Uniform M, F = rawCurl 1 E := by
  obtain ⟨B,sym,e⟩ := p
  have diag (i : Axis) : B i i = 0 := by
    have z := sym i i
    have v : (2:ℝ) • B i i = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp z
    exact (smul_eq_zero.mp v).resolve_left (by norm_num)
  have d (i : Axis) : delta i (0:Uniform M) = 0 := by funext x; simp [delta,jump]
  refine ⟨fun i => B (i+2) (i+1),?_⟩
  funext i
  rw [e,raw_cyclic,Fin.sum_univ_three]
  fin_cases i
  · change delta 0 (B 0 0) + delta 1 (B 1 0) + delta 2 (B 2 0) =
      delta 1 (B 1 0) - delta 2 (B 0 2)
    rw [diag,d,zero_add,sym 2 0,delta_neg,sub_eq_add_neg]
  · change delta 0 (B 0 1) + delta 1 (B 1 1) + delta 2 (B 2 1) =
      delta 2 (B 2 1) - delta 0 (B 1 0)
    rw [diag,d,add_zero,sym 0 1,delta_neg,sub_eq_add_neg,add_comm]
  change delta 0 (B 0 2) + delta 1 (B 1 2) + delta 2 (B 2 2) =
    delta 0 (B 0 2) - delta 1 (B 2 1)
  rw [diag,d,add_zero,sym 1 2,delta_neg,sub_eq_add_neg]

#print axioms raw_cyclic
#print axioms exactField.potential

end YMCS.Peak.Lattice
