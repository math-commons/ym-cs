import CloverShellChargeBalance
import CloverShellRoom
/-! A common macroscopic cube fits every sufficiently fine rectangle, for any fixed stencil width. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}

def physicalArm (h : L ∈ sizes) (t : Axis) : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L) :=
  ⟨fun r => (r.sides t).val,fun r => r.counts t,L t,h t,by
    have v : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
    exact tendsto_pi_nhds.mp v.snd_nhds t⟩

lemma spacing (L : Period) : Tendsto (fun r : Mesh 1 => r.a) (approach thermalNode L) (𝓝 0) :=
  (tendsto_comap_iff.mp tendsto_id).fst_nhds

def commonArm (r : ℕ) (L : Period) (p : 0 < δ) :
    Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L) :=
  ⟨fun o => span r (blocks δ o),fun o => le_trans (by omega : 2 ≤ 2*(r+1))
    (span_large r (blocks_pos δ o)),2*δ*((r:ℝ)+1),by positivity,by
    refine (((block_length (r:=id) (spacing L) p).const_mul 2).mul_const
      ((r:ℝ)+1)).congr fun o => ?_
    simp only [id_eq,span,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    ring⟩

lemma fits_arm (h : L ∈ sizes) (r : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ t : Axis, span r (blocks δ o) ≤ (o.sides t).val := by
  obtain ⟨D,p,v⟩ := room h
  let δ := D / ((r:ℝ)+1)
  have g : 0 < δ := by unfold δ; positivity
  refine ⟨δ,g,eventually_all.mpr fun t => ?_⟩
  have u : (commonArm r L g).size < (physicalArm h t).size := by
    change 2*δ*((r:ℝ)+1) < L t
    rw [mul_assoc,show δ*((r:ℝ)+1) = D from div_mul_cancel₀ _ (by positivity)]
    linarith [v t]
  have q := ((physicalArm h t).reaches.sub (commonArm r L g).reaches)
  filter_upwards [q.eventually (lt_mem_nhds (sub_pos.mpr u))] with o e
  have a := sub_pos.mp e
  have b := le_of_mul_le_mul_left a.le o.pos
  change ((span r (blocks δ o):ℕ):ℝ) ≤ (o.sides t).val at b
  exact_mod_cast b

lemma reciprocal (L : Period) (p : 0 < δ) :
    Tendsto (fun o : Mesh 1 => 1 / ((2*blocks δ o:ℕ):ℝ)) (approach thermalNode L) (𝓝 0) := by
  have t := (spacing L).div ((block_length (r:=id) (spacing L) p).const_mul 2) (by positivity)
  rw [zero_div] at t
  refine t.congr fun o => ?_
  have g := o.pos
  have h := blocks_pos δ o
  simp only [Pi.div_apply,id_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

end Unpaired

end YMCS.Marked.Shell
end
