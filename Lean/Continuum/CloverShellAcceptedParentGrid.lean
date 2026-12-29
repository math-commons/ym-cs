import CloverShellAcceptedSigned
/-! Recover the actual coarser parent of a mesh whose side counts are divisible by the blocking power. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}

def Divisible (l : ℕ+) (θ : ℝ) (q : Mesh 1) :=
  ∀ i, radixStep l.val θ q ∣ (q.sides i).val

lemma make_parent (l : ℕ+) (n : ℕ) (q : Mesh 1)
    (h : q.a * (l.val:ℝ)^n ≤ 1/2) (d : ∀ i, l.val^n ∣ (q.sides i).val)
    (b : ∀ i, 2 ≤ (q.sides i).val / (l.val^n)) :
    ∃ o, Refines l n o q := by
  let M : Shape := fun i => ⟨(q.sides i).val / (l.val^n),by have := b i;omega⟩
  have y : q.sides = inputGrid l n M := by
    funext i
    apply PNat.eq
    rw [input_size]
    exact (Nat.mul_div_cancel' (d i)).symm
  have f : 0 < q.a * (l.val:ℝ)^n := mul_pos q.pos (by positivity)
  let r : Mesh 1 := ⟨1/2,by norm_num,q.sides,q.counts,⟨2,by decide⟩,le_rfl,by norm_num⟩
  obtain ⟨x,u,w⟩ := nearest_ref r f h
  refine ⟨⟨_,f,M,b,x,u,w⟩,y,?_⟩
  exact (mul_div_cancel_right₀ q.a (by positivity : (l.val:ℝ)^n ≠ 0)).symm

lemma parent_eventually (g : 1 < l.val) (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L,
      Divisible l θ q → ∃ o, Refines l (gridDepth l.val θ q) o q := by
  have z : Tendsto (lengths (R:=1)) (approach thermalNode L) (𝓝 L) :=
    (tendsto_comap_iff.mp (tendsto_id : Tendsto (id : Mesh 1 → Mesh 1)
      (approach thermalNode L) _)).snd_nhds
  let S (i : Axis) : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L) :=
    ⟨fun q => (q.sides i).val,fun q => q.counts i,L i,w i,tendsto_pi_nhds.mp z i⟩
  have y := (radix_small g a c L).2
  filter_upwards [y.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_all.mpr (fun i => (output_grows (S i) g a c).eventually
      (eventually_ge_atTop 2))] with q h u v
  exact make_parent l _ q (by simpa only [radixStep,Nat.cast_pow] using h.le) v u

end MarkFlow

end YMCS.Marked.Shell
end
