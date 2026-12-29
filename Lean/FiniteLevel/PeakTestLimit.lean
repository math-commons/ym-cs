import PeakTestFirst
/-!
# Taking the directional limit on one fixed finite grid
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

theorem Bounded.dual_error (p : Bounded E) (hh : 0 < h) (sm : h ≤ 1) (i : Axis) (x : Site M) :
    ‖dual (testField E h) h i x - rawCurl 1 E i x‖ ≤ 28*h^2 := by
  have w := p.raw_error hh sm i x
  rw [raw_eq _ hh,Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at w
  exact le_of_mul_le_mul_left (w.trans_eq (by ring)) (sq_pos_of_pos hh)

theorem Bounded.limit (p : Bounded E) :
    Tendsto (fun h => dual (testField E h) h) (𝓝[>] (0:ℝ)) (𝓝 (rawCurl 1 E)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun h : ℝ => 28*h^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(28:ℝ))).mul
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))).pow 2)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with h hh sm
  exact p.dual_error hh (le_of_lt sm) i x

#print axioms Bounded.limit

end YMCS.Peak.Lattice
