import WilsonSpaceTailTriangle
/-!
# An explicit small lift of either discretized spatial coordinate
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


def arc (δ : ℝ) : Set UnitAddCircle :=
  (fun t : ℝ => (t : UnitAddCircle)) '' Set.Ioo (-δ) δ

lemma arc_nhds {δ : ℝ} (d : 0 < δ) : arc δ ∈ 𝓝 (0:UnitAddCircle) := by
  have a : IsOpenMap (fun t : ℝ => (t:UnitAddCircle)) := QuotientAddGroup.isOpenMap_coe
  exact (a _ isOpen_Ioo).mem_nhds ⟨0,⟨by linarith,d⟩,rfl⟩

theorem short_axis {n : ℕ} [NeZero n] {x : ZMod n} {δ : ℝ}
    (h : ZMod.toAddCircle x ∈ arc δ) :
    ∃ m : ℤ, x = (m:ZMod n) ∧ |(m:ℝ)| ≤ δ * n := by
  obtain ⟨t,e,a⟩ := h
  dsimp only at a
  rw [ZMod.toAddCircle_apply] at a
  have w : ((t - x.val/n:ℝ):UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,a,sub_self]
  obtain ⟨k,b⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp w
  let m : ℤ := k * n + x.val
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have r : (m:ℝ) / n = t := by
    rw [zsmul_eq_mul,mul_one] at b
    simp only [m,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,mul_div_cancel_right₀ _ p.ne']
    linarith only [b]
  refine ⟨m,ZMod.toAddCircle_injective n ?_,?_⟩
  · rw [ZMod.toAddCircle_apply,ZMod.toAddCircle_intCast,r]
    exact a.symm
  have y := (abs_lt.mpr e).le
  rwa [← r,abs_div,abs_of_pos p,div_le_iff₀ p] at y

#print axioms arc_nhds
#print axioms short_axis
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
