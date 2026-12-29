import CloverShellCoarseJoint
/-! Choose a single comparison cube on the same block lattice, with a vanishing physical change of side length. -/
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
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def roundSide (θ : ℝ) (q : Mesh 1) : ℕ+ :=
  ⟨q.ref.val + toMultiple (powerStride θ q) q.ref.val,
    lt_of_lt_of_le q.ref.pos (Nat.le_add_right _ _)⟩

def roundCube (θ : ℝ) (q : Mesh 1) : Mesh 1 :=
  {q with sides := cube (roundSide θ q)
          counts := fun _ => q.ref_count.trans (Nat.le_add_right _ _)}

lemma round_multiple (θ : ℝ) (q : Mesh 1) (d : Axis) :
    powerStride θ q ∣ ((roundCube θ q).sides d).val := by
  have u : 0 < powerStride θ q := lt_of_lt_of_le one_pos (le_max_left _ _)
  have v := toMultiple_dvd u q.ref.val 0
  rw [zero_mul,add_zero] at v
  exact v

theorem round_limit {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) (L : Period) :
    Tendsto (roundCube θ) (approach thermalNode L) (approach thermalNode (fun _ => 1)) := by
  obtain ⟨_,v⟩ := any_power a b 3
  have y := (v L).near (J:=fun q => toMultiple (powerStride θ q) q.ref.val)
    ⟨1,fun q => by rw [one_mul]; exact toMultiple_le _ _⟩
  have t := (referenceArm L).reaches.add y.2
  change Tendsto (fun q : Mesh 1 => q.a * (q.ref.val:ℝ) + q.a *
    (toMultiple (powerStride θ q) q.ref.val:ℝ)) _ (𝓝 (1+0)) at t
  rw [add_zero] at t
  refine tendsto_comap_iff.mpr ((spacing L).prodMk_nhds (tendsto_pi_nhds.mpr fun d => ?_))
  refine t.congr fun q => ?_
  change _ = q.a * (((q.ref.val+toMultiple (powerStride θ q) q.ref.val:ℕ)):ℝ)
  rw [Nat.cast_add,mul_add]
end Unpaired

end YMCS.Marked.Shell
end
