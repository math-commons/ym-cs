import CloverShellLocal
/-! At fixed positive physical volume the remaining logarithmic price per site goes to zero on both meshes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}

lemma count_volume (r : Mesh 1) : Forest.count r.sides * r.a^3 = ∏ i, lengths r i := by
  have e := card_scaled r
  rw [count_link] at e
  linarith

lemma cube_count (r : Mesh 1) :
    Forest.count (cube r.ref) * r.a^3 = (r.a * r.ref.val)^3 := by
  have f (N : Shape) : Fintype.card (Site N) = ∏ i, (N i).val := by simp [Site]
  simp [Forest.count,f,cube,Axis,mul_pow,mul_comm]

lemma log_correction {S : ι → Shape}
    (a : Tendsto (fun i => (r i).a) l (𝓝 0)) (b : 0 < u)
    (v : Tendsto (fun i => Forest.count (S i) * (r i).a^3) l (𝓝 u)) :
    Tendsto (fun i => 9 * Real.log (beta 1 (r i).a) / Forest.count (S i)) l (𝓝 0) := by
  have B := large_beta a
  have y : Tendsto (fun i => beta 1 (r i).a * (r i).a^3) l (𝓝 0) := by
    have t := (a.pow 2).const_mul 4
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at t
    refine t.congr fun i => ?_
    have e := (r i).pos
    rw [beta,mul_one]
    field_simp
  have d : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have q := (d.comp B).mul (y.div v b.ne') |>.const_mul 9
  rw [zero_div,mul_zero,mul_zero] at q
  refine q.congr fun i => ?_
  simp only [Function.comp_apply,Pi.div_apply]
  have e := (r i).pos
  have z := beta_pos (r i)
  have w := count_pos (S i)
  field_simp

theorem both_volumes (h : Tendsto r l (approach thermalNode L)) :
    Tendsto (fun i => Forest.count (r i).sides * (r i).a^3) l (𝓝 (∏ j, L j)) ∧
    Tendsto (fun i => Forest.count (cube (r i).ref) * (r i).a^3) l (𝓝 1) := by
  have p : Tendsto (fun i => lengths (r i)) l (𝓝 L) := (tendsto_comap_iff.mp h).snd_nhds
  have z := (old_length h).pow 3
  rw [one_pow] at z
  simp only [count_volume,cube_count]
  exact ⟨tendsto_finsetProd univ fun j _ => tendsto_pi_nhds.mp p j,z⟩

end YMCS.Marked.Shell
end
