import TorusStressActive
/-! All cyclic replicas and their block extensions remain admissible without rounding a side. -/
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

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}
open Shell.Unpaired Shell.MarkFlow

lemma patch_divides (q : Mesh 1) (a : 2 ≤ n) (b : 2 ≤ m) (c : 2 ≤ j)
    (u : radixStep o.val θ q ∣ n) (v : radixStep o.val θ q ∣ m)
    (w : radixStep o.val θ q ∣ j) :
    Divisible o θ (patch q n m j) := by
  have z : patch q n m j = submesh q n m j a b c := by
    simp only [patch,submesh,max_eq_right a,max_eq_right b,max_eq_right c]
  rw [z]
  intro i
  show radixStep o.val θ q ∣ (dim n m j i).val
  fin_cases i
  · change _ ∣ (Bridge.Chart.length m).val
    rwa [length_val (by omega : 0 < m)]
  · change _ ∣ (Bridge.Chart.length j).val
    rwa [length_val (by omega : 0 < j)]
  change _ ∣ (Bridge.Chart.length n).val
  rwa [length_val (by omega : 0 < n)]

lemma deep_patch (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p₀ : 0 < t) (r : 0 < x) (s : 0 < y)
    (c : tracks (fun i => (Q i).a) l N t)
    (e : tracks (fun i => (Q i).a) l M x)
    (g : tracks (fun i => (Q i).a) l J y)
    (v : ∀ᶠ i in l, radixStep o.val θ (Q i) ∣ N i ∧ radixStep o.val θ (Q i) ∣ M i ∧
      radixStep o.val θ (Q i) ∣ J i) :
    Tendsto (fun i => countDepth o τ o.val θ (patch (Q i) (N i) (M i) (J i))) l atTop := by
  have q := (patch_data d p₀ r s c e g 0).1
  refine (measured_depths p u a b (cell_live p₀ r s)).2.1.comp
    (tendsto_inf.mpr ⟨q,tendsto_principal.mpr ?_⟩)
  filter_upwards [v,many d c p₀ 2,many d e r 2,many d g s 2] with i w j₀ n₀ m₀
  exact patch_divides (Q i) j₀ n₀ m₀ w.1 w.2.1 w.2.2

end YMCS.Marked.Stress
end
