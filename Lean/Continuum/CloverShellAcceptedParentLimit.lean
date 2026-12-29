import CloverShellAcceptedParentGrid
/-! Project the aligned subfamily to coarser physical meshes. No fixed rates of approach of the periods are required. -/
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

def parentAt (l : ℕ+) (θ : ℝ) (q : Mesh 1) : Mesh 1 :=
  if h : ∃ o, Refines l (gridDepth l.val θ q) o q then h.choose else q

lemma parent_eq (h : Refines l (gridDepth l.val θ q) o q) :
    o.a = q.a * (radixStep l.val θ q : ℝ) := by
  rw [radixStep,Nat.cast_pow,h.spacing,div_mul_cancel₀ _ (by positivity)]

lemma parent_good (g : 1 < l.val) (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes)
    (x : Tendsto Q G (approach thermalNode L)) (d : ∀ᶠ i in G, Divisible l θ (Q i)) :
    ∀ᶠ i in G, Refines l (gridDepth l.val θ (Q i)) (parentAt l θ (Q i)) (Q i) := by
  filter_upwards [x.eventually (parent_eventually g a c w),d] with i h u
  rw [parentAt,dif_pos (h u)]
  exact (h u).choose_spec

lemma parent_limit (g : 1 < l.val) (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes)
    (x : Tendsto Q G (approach thermalNode L)) (d : ∀ᶠ i in G, Divisible l θ (Q i)) :
    Tendsto (fun i => parentAt l θ (Q i)) G (approach thermalNode L) := by
  have h := parent_good g a c w x d
  have u : Tendsto (fun i => (parentAt l θ (Q i)).a) G (𝓝 0) :=
    ((radix_small g a c L).2.comp x).congr' (h.mono fun _ v => (parent_eq v).symm)
  have t : Tendsto (fun i => lengths (parentAt l θ (Q i))) G (𝓝 L) :=
    (tendsto_comap_iff.mp x).snd_nhds.congr' (h.mono fun _ v => v.same)
  exact tendsto_comap_iff.mpr (u.prodMk_nhds t)

end MarkFlow

end YMCS.Marked.Shell
end
