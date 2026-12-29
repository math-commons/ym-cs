import LocalPhase
/-!
# From one fixed cube to divergent readings on the infinite plane
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox
open Finset
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
open SiteCut

namespace LocalPair
variable {l n m r : ℕ} {c : Free.Span} {P : Plan m}
theorem unbounded.growth (u : unbounded l c m) (s : ThermalBound.Scalar l r) :
    ∃ (A : ℕ → Plan m), (∀ i, Valid (A i) ∧ Free.Fits (A i) c) ∧
      Tendsto (fun i => ‖InfiniteBox.plane l (A i)‖) atTop atTop := by
  unfold unbounded at u
  choose A H h using u
  have q := fun i => (h i).2.2
  obtain ⟨z,φ,b,t,v⟩ := phase q
  let Y := A ∘ φ
  let D := fun i => (H (φ i))⁻¹
  have a : ∀ i, Valid (Y i) ∧ Free.Fits (Y i) c :=
    fun i => ⟨(h (φ i)).1,(h (φ i)).2.1⟩
  have p : ∀ i, 0 < D i := fun i => inv_pos.mpr (q (φ i)).pos
  have d : Tendsto D atTop (𝓝 0) := (small q).comp t.tendsto_atTop
  have y : Free.FreeSeed atTop l Y c D := by
    refine ⟨Eventually.of_forall fun i => ⟨(a i).1,(a i).2,p i,?_⟩,?_⟩
    · rw [show (D i)⁻¹ = H (φ i) from inv_inv _]
      exact (q (φ i)).full (a i).1 (a i).2
    exact (Free.free_sharp_view (Eventually.of_forall a) D l).mpr
      (by
        have g := v.norm
        rw [b] at g
        apply g.congr
        intro i
        change ‖(D i:ℂ) * InfiniteBox.physical l (Y i) (Free.cube c)‖ = _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p i)])
  have vv : Tendsto (fun i => (D i:ℂ) * InfiniteBox.physical l (Y i) (Free.cube c))
      atTop (𝓝 z) := v
  refine ⟨Y,a,tendsto_atTop.2 fun B => ?_⟩
  have e := d.mul_const B
  rw [zero_mul] at e
  filter_upwards [e.eventually_lt (y.plane_complex s vv).norm (by rw [b]; norm_num)] with i j
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p i)] at j
  exact (lt_of_mul_lt_mul_left j (p i).le).le

theorem unbounded.active (u : unbounded l c m) (s : ThermalBound.Scalar l r) : Survives l := by
  obtain ⟨A,v,t⟩ := u.growth s
  by_contra h
  have e : Elementary.Constant l := (Elementary.constant_iff s).mpr h
  let M := fun p : Fin m → Torus.Label => ‖InfiniteBox.plane l ⟨p,Elementary.row m⟩‖
  obtain ⟨i,q⟩ := (t.eventually (eventually_gt_atTop (∑ p : Fin m → Torus.Label, M p))).exists
  have a := e.equal (A i).labels (v i).1.1 (Elementary.row_inj m)
  exact q.not_ge ((congrArg norm a).le.trans
    (single_le_sum (f:=M) (fun _ _ => norm_nonneg _) (mem_univ _)))

#print axioms unbounded.growth
#print axioms unbounded.active

end LocalPair
end FiveBox
end YMCS.Marked.FiniteLevel
