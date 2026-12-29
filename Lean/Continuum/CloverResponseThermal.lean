import CloverResponseRescale
/-! Thermal convergence for moving coupling and all choices of nearest counts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1} {d : ι → ℝ}

lemma small_round (w : Tendsto r l (approach thermalNode L)) (p : 0 < t)
    (b : Tendsto d l (𝓝 t)) :
    ∀ᶠ i in l, 0 < d i ∧ 2*((r i).a*factor (d i)) ≤ 1 := by
  have a : Tendsto (fun i => (r i).a) l (𝓝 0) :=
    (tendsto_comap_iff.mp w).fst_nhds
  have g := (a.mul (b.inv₀ p.ne')).const_mul 2
  rw [zero_mul,mul_zero] at g
  filter_upwards [b.eventually (lt_mem_nhds p),g.eventually (gt_mem_nhds zero_lt_one)]
    with i e h
  change 0 < d i at e
  exact ⟨e,by rw [factor,if_pos e]; exact le_of_lt h⟩

lemma old_length (w : Tendsto r l (approach thermalNode L)) :
    Tendsto (fun i => (r i).a * (r i).ref.val) l (𝓝 1) := by
  have a : Tendsto (fun i => (r i).a) l (𝓝 0) :=
    (tendsto_comap_iff.mp w).fst_nhds
  have u : Tendsto (fun i => (r i).a/2) l (𝓝 0) := by simpa using a.div_const 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g:=fun i => 1-(r i).a/2) (h:=fun i => 1+(r i).a/2)
    (by simpa using u.const_sub 1) (by simpa using u.const_add 1)
    (fun i => by linarith only [(abs_le.mp (r i).nearest).1])
    (fun i => by linarith only [(abs_le.mp (r i).nearest).2])

theorem both_boxes (w : Tendsto r l (approach thermalNode L)) (p : 0 < t)
    (b : Tendsto d l (𝓝 t)) :
    Tendsto (fun i => mainBox (r i) (d i)) l (approach thermalNode (fun j => L j/t)) ∧
    Tendsto (fun i => oldBox (r i) (d i)) l (approach thermalNode (fun _ => 1/t)) := by
  have a : Tendsto (fun i => (r i).a) l (𝓝 0) :=
    (tendsto_comap_iff.mp w).fst_nhds
  have h : Tendsto (fun i => lengths (r i)) l (𝓝 L) :=
    (tendsto_comap_iff.mp w).snd_nhds
  have e : (fun i => (roundAt (r i) (d i)).a) =ᶠ[l] fun i => (r i).a/d i := by
    filter_upwards [small_round w p b] with i u
    rw [(roundAt (r i) (d i)).exact_small u.2,factor,if_pos u.1,div_eq_mul_inv]
  have z : Tendsto (fun i => (roundAt (r i) (d i)).a) l (𝓝 0) :=
    Tendsto.congr' e.symm (by have y := a.div b p.ne'; rw [zero_div] at y; exact y)
  constructor
  · refine tendsto_comap_iff.mpr (z.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_))
    refine ((tendsto_pi_nhds.mp h j).div b p.ne').congr' ?_
    filter_upwards [e] with i g
    simp only [Pi.div_apply,lengths,mainBox,g,div_mul_eq_mul_div]
  refine tendsto_comap_iff.mpr (z.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_))
  refine ((old_length w).div b p.ne').congr' ?_
  filter_upwards [e] with i g
  simp only [Pi.div_apply,lengths,oldBox,cube,g,div_mul_eq_mul_div]

end YMCS.Marked.Replicas
end
