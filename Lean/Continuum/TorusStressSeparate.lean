import TorusStressVary
/-! Each error on the selected interval is necessary. Together they recover the one-point limit at the original multiplier. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}
variable {U H : Mesh 1 → ℝ}

theorem WindowData.contact (d : WindowData k L U z) (w : PointData k P)
    (e : L ∈ sizes) :
    Tendsto (fun q => averageAt (Stress.contact q k) (U q)) (approach thermalNode L)
      (𝓝 (-2*z - 3 * (∏ i, L i) * P L)) := by
  have m := w.any_average e d.1 d.2.1
  refine ((d.2.2.const_mul (-2)).sub (((vol_limit L).const_mul 3).mul m)).congr fun q => ?_
  rw [← mean_identity q k (d.1 q).1,add_sub_cancel_left]

theorem WindowData.test (d : WindowData k L U z) (w : PointData k P)
    (e : L ∈ sizes) : WindowTest k L U :=
  ⟨⟨_,d.contact w e⟩,w.any_wedge e d.1 d.2.1⟩

theorem WindowData.point (d : WindowData k L U z) (e : L ∈ sizes)
    (c : Tendsto (fun q => averageAt (Stress.contact q k) (U q)) (approach thermalNode L) (𝓝 x))
    (m : Tendsto (fun q => wedge (feedback q k) (U q)) (approach thermalNode L) (𝓝 0)) :
    Tendsto (firstReal k) (approach thermalNode L) (𝓝 ((-2*z-x)/(3*∏ i, L i))) := by
  have a : 0 < ∏ i, L i := prod_pos fun i _ => e i
  have h := (((d.2.2.const_mul (-2)).sub c).div ((vol_limit L).const_mul 3)
    (by positivity)).sub m
  rw [sub_zero] at h
  refine h.congr fun q => ?_
  have r := vol_pos q
  rw [Pi.div_apply,← mean_identity q k (d.1 q).1,add_sub_cancel_right,
    mul_div_cancel_left₀ _ (show 3 * (∏ i, lengths q i) ≠ 0 by positivity),
    mean_error q k (d.1 q).1 (d.1 q).2,sub_sub_cancel]

theorem first_window (k : ℤ) (d : ∀ L ∈ sizes, ∃ z, WindowData k L U z) :
    FirstEstimate k ↔ ∀ L ∈ sizes, WindowTest k L U := by
  constructor
  · intro w L e
    obtain ⟨A,a⟩ := point_data w
    obtain ⟨z,b⟩ := d L e
    exact b.test a e
  intro w L e
  obtain ⟨⟨x,c⟩,m⟩ := w L e
  obtain ⟨z,b⟩ := d L e
  exact ⟨_,b.point e c m⟩

end YMCS.Marked.Stress
end
