import TorusStressTriple
/-! Retained histories yield the same scalar signal, with no sign condition on their partial sums. -/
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
variable {W : ι → ℕ} {w : ℕ}
open Real
variable {G : ι → ℕ → ℝ}

def keptSignal (q : Mesh 1) (k : ℤ) (R : Selection) (n w m j : ℕ) :=
  triple (fun i => massLog q k R i m j) n w

lemma kept_cancel (q : Mesh 1) (k : ℤ) (R : Selection) (n w m j : ℕ) :
    triple (fun i => measured q k R i m j) n w = keptSignal q k R n w m j := by
  simp only [triple,measured,keptSignal,Nat.cast_add]
  ring_nf

lemma retained_limit (f : Replicas.Profile k P) (g : Reliable k R)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (r : 0 < x) (s : 0 < y)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y) :
    movingLimit (fun i => (Q i).a) l (fun i n => measured (Q i) k R n (M i) (J i))
      (fun t => rect P t x y) := by
  intro t p N a
  have m := (measured_error (Q:=Q) g d p r s a b c).mul d
  rw [mul_zero] at m
  apply (same_reading (panel_limit (Q:=Q) f d r s b c t p N a)).mpr
  exact m.congr fun i => div_mul_cancel₀ _ (Q i).pos.ne'

theorem kept_limit (f : Replicas.Profile k P) (g : Reliable k R)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : 0 < t) (r : 0 < x) (s : 0 < y)
    (a : tracks (fun i => (Q i).a) l N t)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y)
    (v : tracks (fun i => (Q i).a) l W 1) :
    Tendsto (fun i => keptSignal (Q i) k R (N i) (W i) (M i) (J i)) l
      (𝓝 (contrast (fun u => rect P u x y) t)) :=
  (triple_limit (retained_limit (Q:=Q) f g d r s b c) p a v).congr
    fun i => kept_cancel (Q i) _ _ _ _ _ _

end YMCS.Marked.Stress
end
