import TorusStressSeparate
/-! One interval per physical mesh, with either geometric measurement as the guide. -/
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

lemma Agrees.right {z : ℝ}
    (w : Agrees (approach thermalNode L) (fun q => balance q k) H z) :
    WindowData k L (fun q => 1 + H q) z :=
  ⟨fun q => (w.off q).2,w.ends.2,w.2.2.2⟩

lemma Agrees.left {z : ℝ}
    (w : Agrees (approach thermalNode L) (fun q => balance q k) H z) :
    WindowData k L (fun q => 1 - H q) z :=
  ⟨fun q => (w.off q).1,w.ends.1,w.2.2.1⟩

def endpoint (k : ℤ) (q : Mesh 1) := 1 + chosen k q

theorem endpoint_data (f : Replicas.Profile k P) (h : Regular P) (e : L ∈ sizes) :
    WindowData k L (endpoint k) (stress P L 1) :=
  (chosen_agrees f h e).right

theorem first_single (k : ℤ) :
    FirstEstimate k ↔ ∀ L ∈ sizes, WindowTest k L (endpoint k) := by
  obtain ⟨P,h,f⟩ := actual k
  exact first_window k fun _ e => ⟨_,endpoint_data f h e⟩

theorem fixed_single (k : ℤ) (a : 0 < x) (b : 0 < y) :
    FixedTorusLimit x k y ↔
      (∀ L ∈ sizes, WindowTest k L (endpoint k)) ∧ SeparatedProducts k := by
  rw [clover_criterion k a b,first_single]

theorem fixed_active (k : ℤ) (a : 0 < x) (b : 0 < y) {τ θ : ℝ} {o : ℕ+}
    (p : 0 < τ) (u : 1 < o.val) (r : 0 < θ) (s : θ < 1) :
    FixedTorusLimit x k y ↔
      (∀ L ∈ sizes, WindowTest k L (fun q => 1 + chosenActive k o p θ q)) ∧
      SeparatedProducts k := by
  obtain ⟨P,h,f⟩ := actual k
  rw [clover_criterion k a b,first_window k (U:=fun q => 1 + chosenActive k o p θ q)
    (fun _ e => ⟨_,(near_active f h e p u r s).right⟩)]

end YMCS.Marked.Stress
end
