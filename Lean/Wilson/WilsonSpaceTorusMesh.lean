import WilsonSpaceTorusPoles
/-!
# Every translation on the limiting torus is approximated by mesh translations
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

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)


def RefinesSpace (N : ℕ → Shape) :=
  ∀ v : Area, ∃ x : ∀ i, Plane.Base (N i), Tendsto (fun i => chart (N i) (x i)) atTop (𝓝 v)

lemma approximate_axis (L : ℕ → ℕ+) (g : Tendsto (fun i => (L i).val) atTop atTop)
    (v : UnitAddCircle) :
    ∃ x : ∀ i, ZMod (L i).val, Tendsto (fun i => ZMod.toAddCircle (x i)) atTop (𝓝 v) := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective v
  let m := slotAt (fun i => (L i).val) t
  have q : Tendsto (fun i => (m i:ℝ)/(L i).val) atTop (𝓝 t) := by
    have y := (tendsto_const_nhds (x:=t)).sub
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp g))
    rw [sub_zero] at y
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le y tendsto_const_nhds ?_ ?_
    · intro i
      have z := Nat.cast_pos (α:=ℝ) |>.mpr (L i).pos
      simp only [Function.comp_apply]
      rw [le_div_iff₀ z,sub_mul,inv_mul_cancel₀ z.ne']
      exact sub_le_iff_le_add.mpr (Int.lt_floor_add_one _).le
    exact fun i => (div_le_iff₀ (Nat.cast_pos.mpr (L i).pos)).mpr (Int.floor_le _)
  refine ⟨fun i => (m i : ZMod (L i).val),?_⟩
  simp_rw [ZMod.toAddCircle_intCast]
  exact (AddCircle.continuous_mk' 1).continuousAt.tendsto.comp q

theorem refines_space (x : Tendsto (fun i => (N i 0).val) atTop atTop)
    (y : Tendsto (fun i => (N i 1).val) atTop atTop) : RefinesSpace N := by
  rintro ⟨v,w⟩
  obtain ⟨p,a⟩ := approximate_axis (fun i => N i 0) x v
  obtain ⟨q,b⟩ := approximate_axis (fun i => N i 1) y w
  exact ⟨fun i => (p i,q i),a.prodMk_nhds b⟩

#print axioms approximate_axis
#print axioms refines_space
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
