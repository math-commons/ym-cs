import OneRadian
import ContinuousRoot
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open scoped ContDiff
open YMCS.Stationary Germ
variable {τ β : ℝ} {A : Field (fine l M) → ℝ} {J : Schur.Cov (fine l M)}
    (B : Branch l M β τ A)

lemma coords_regular : ∀ᶠ V in 𝓝 (1 : Field M), ContinuousAt coord V := by
  have k : ∀ᶠ V in 𝓝 (1 : Field M), ∀ i, ((V i).val 0 0).re ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    have m : Continuous (fun V : Field M => ((V i).val 0 0).re) :=
      Complex.continuous_re.comp ((continuous_apply i).subtype_val.matrix_elem _ _)
    exact m.continuousAt.eventually_ne (by simp)
  filter_upwards [k] with V h
  refine continuousAt_pi.mpr fun e => continuousAt_pi.mpr fun i => ?_
  have c (j) : Continuous (fun U : Field M => (U e).val 0 j) :=
    (continuous_apply e).subtype_val.matrix_elem 0 j
  have a : Continuous (fun U : Field M => (color (U e).val i).re) := by
    unfold color
    split_ifs <;> simp only [Complex.ofReal_re]
    · exact Complex.continuous_im.comp (c 0)
    · exact Complex.continuous_re.comp (c 1)
    · exact Complex.continuous_im.comp (c 1)
  exact (((Complex.continuous_re.comp (c 0)).continuousAt).inv₀ (h e)).mul a.continuousAt

def Location (V : Field M) :=
  ContinuousAt B.center V ∧ ContinuousAt coord V ∧ lift (coord V) = V ∧
    ContDiffAt ℝ ω (Slice.physical B) (coord V,0) ∧ score (Slice.physical B) (coord V,0) = 0

theorem local_continuity (h : Solved τ (fine l M) β J A) (p : 0 < τ) :
    ∀ᶠ V in 𝓝 (1:Field M), Location B V := by
  obtain ⟨o,r,w,_⟩ := Slice.data h
  have z := analytic_center B r o p w
  have c : ∀ᶠ a in 𝓝 (0:Space M), FieldAt (fun v => B.center (lift v)) a := by
    exact eventually_all.mpr fun e => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => (z e i j).eventually (by simp)
  have m : Tendsto (fun V : Field M => (coord V,(0:Space2 l M))) (𝓝 1) (𝓝 0) :=
    cont_coord.prodMk_nhds tendsto_const_nhds
  have g := m.eventually ((regular_physical B r o p w).eventually (by simp))
  filter_upwards [g,cont_coord.eventually (Slice.critical B r o p w),
    coords_regular,cont_coord.eventually c,recover_near.eventually_nhds] with V a b t u v
  refine ⟨?_,t,v.self_of_nhds,a,b⟩
  exact ((limit_fields u).comp t).congr (v.mono fun x e => congrArg B.center e)

theorem unique_form {V : Field M} (h : Location B V)
    (W : Form (Slice.bare l M τ (normalizedAction β A) V (B.center V))) :
    W.op = hessian (Slice.physical B) (coord V,0) := by
  have k := h.2.2.2.1
  have z := h.2.2.2.2
  apply LinearMap.ext
  refine HighForm.conjugate (R := LinearIsometryEquiv.refl ℝ (Space2 l M))
    (Stationary.symmetric k) W.symm (Stationary.second k z) W.second ?_
  exact Eventually.of_forall fun X => by simp only [Slice.physical,h.2.2.1]; rfl


end
end YMCS.Torus.Vacuum.Comparison
