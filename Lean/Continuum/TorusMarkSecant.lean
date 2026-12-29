import TorusMarkIdentity
/-! A sufficient one-point criterion with two separate estimates and no assumed continuum functions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
open YMCS.MarkedIntegral

def SmoothDrive (k : ℤ) (L : Period) :=
  ∃ u δ : ℕ → ℝ, (∀ n, 1 < u n) ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ᶠ r in approach (thermalNode (R:=1)) L,
      dist (drive r k 1) ((∫ t in (1:ℝ)..u n, drive r k t) / (u n - 1)) ≤ δ n

theorem smooth_limit (h : L ∈ sizes) (v : SmoothDrive k L) :
    ∃ z, Tendsto (fun r => drive r k 1) (approach thermalNode L) (𝓝 z) := by
  obtain ⟨u,δ,p,q,d⟩ := v
  have t (n : ℕ) := averaged k h one_pos (zero_lt_one.trans (p n))
  choose w f using t
  have e := FixedGrid.from_reduced (v:=fun n r =>
    (∫ t in (1:ℝ)..u n, drive r k t) / (u n - 1)) (w:=fun n => w n / (u n - 1))
    d (.of_forall fun n => (f n).div_const _)
  have s : Tendsto (fun j => δ j + 1/((j:ℝ)+1)) atTop (𝓝 0) := by
    simpa using q.add tendsto_one_div_add_atTop_nhds_zero_nat
  letI := thermal_samples one_pos L h
  obtain ⟨z,_,g⟩ := FixedGrid.fixed_grid_limit s e
  exact ⟨z,g⟩

theorem first_from_slope
    (s : ∀ L ∈ sizes, SmoothDrive k L)
    (p : ∀ L ∈ sizes, ∃ z, Tendsto (remainder k) (approach thermalNode L) (𝓝 z)) :
    FirstEstimate k := by
  intro L h
  obtain ⟨_,d⟩ := smooth_limit h (s L h)
  obtain ⟨_,w⟩ := p L h
  have t : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) :=
    tendsto_comap
  have v : Tendsto lengths (approach (thermalNode (R:=1)) L) (𝓝 L) := t.snd_nhds
  have b := (tendsto_finsetProd (f:=fun i r => lengths r i) univ
    (fun i _ => (tendsto_pi_nhds.mp v) i)).const_mul 3
  have u : 0 < 3 * ∏ i, L i := mul_pos (by norm_num) (prod_pos fun i _ => h i)
  refine ⟨_,(((d.const_mul (-2)).sub w).div b u.ne').congr fun r => ?_⟩
  have j : 0 < 3 * ∏ i, lengths r i := by
    apply mul_pos (by norm_num)
    exact prod_pos fun i _ => mul_pos r.pos (by exact_mod_cast (r.sides i).property)
  simp only [Pi.div_apply]
  rw [div_eq_iff j.ne',mul_comm (firstReal k r),← first_identity,add_sub_cancel_right]

end YMCS.Marked.Stencil
end
