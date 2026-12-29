import CloverShellBlockGridStrip
/-! Use cyclic covariance to remove the stride separately in each of three directions. -/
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
variable {X : Samples n} {Q : ι → Observation 1 n} {J : ι → ℕ} {θ : ℝ} {l : ℕ} {z : ℂ}
variable {w : ℝ → ℕ}

def OnStride (w : ℝ → ℕ) (l : ℕ) (D : Finset Axis) :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n, ∃ z,
    Tendsto (localRead l p) (strideNode w D X) (𝓝 z)

theorem OnStride.rotate {A B : Finset Axis} (v : OnStride w l A)
    (h : ∀ d ∈ A, cyc d ∈ B) : OnStride w l B := by
  intro n u p X x
  obtain ⟨z,t⟩ := v n u (backLabel ∘ p) _ (rotate_separated x)
  have y : Tendsto rotateObs (strideNode w B X) (strideNode w A (rotateData X)) := by
    refine tendsto_inf.mpr ⟨(rotate_limit X).mono_left (stride_le _ _ _),tendsto_principal.mpr ?_⟩
    filter_upwards [on_stride (tendsto_id : Tendsto id (strideNode w B X) _)] with q a
    exact fun d b => a (cyc d) (h d b)
  exact ⟨z,(t.comp y).congr fun o => rotate_local _ _ o⟩

lemma OnStride.drop {A : Finset Axis} (v : OnStride w l (insert 2 A))
    (c : Covers w) : OnStride w l A := by
  intro n u p X x
  obtain ⟨z,t⟩ := v n u p X x
  exact ⟨z,drop_stride l c x (by omega) p t⟩

lemma OnStride.clear (v : OnStride w l univ) (c : Covers w) :
    OnStride w l ∅ := by
  have s : OnStride w l (insert 2 {0,1}) := by
    rw [show (insert 2 {0,1} : Finset Axis) = univ by decide]
    exact v
  have t : OnStride w l (insert 2 {1}) :=
    (s.drop c).rotate (by decide)
  have e : OnStride w l (insert 2 ∅) :=
    (t.drop c).rotate (by decide)
  exact e.drop c

theorem stride_all (l : ℕ) (c : Covers w) :
    SeparatedProducts l ↔ OnStride w l univ := by
  constructor
  · intro h n u p X x
    obtain ⟨z,t⟩ := h n u p X x
    exact ⟨z,t.mono_left (stride_le _ _ _)⟩
  intro h n u p X x
  obtain ⟨z,t⟩ := h.clear c n u p X x
  have w : strideNode w ∅ X = approach fieldNode X := by simp [strideNode]
  rw [w] at t
  exact ⟨z,t⟩
end Unpaired

end YMCS.Marked.Shell
end
