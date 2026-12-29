import TorusStressRetain
/-! Preservation of the force for every admissible thickness with vanishing physical width. -/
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

def corrected (q : Mesh 1) (k : ℤ) (R : Selection) (n u m j : ℕ) :=
  (measured q k R u m j - measured q k R n m j) / (q.a*u-q.a*n)

lemma scale_down {g h a : ι → ℝ}
    (v : Tendsto (fun i => g i / a i) l (𝓝 0))
    (p : ∀ i, 0 < a i) (z : ∀ᶠ i in l, a i ≤ h i) :
    Tendsto (fun i => g i / h i) l (𝓝 0) := by
  have d := v.abs
  rw [abs_zero] at d
  apply squeeze_zero_norm' _ d
  filter_upwards [z] with i e
  rw [Real.norm_eq_abs,abs_div,abs_div,abs_of_pos (p i),abs_of_pos ((p i).trans_le e)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (p i) e

lemma width_limit (f : Replicas.Profile k P) (w : Regular P) (g : Reliable k R)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : 0 < t) (r : 0 < x) (s : 0 < y)
    (a : tracks (fun i => (Q i).a) l N t)
    (e : tracks (fun i => (Q i).a) l K t)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y) (h : ∀ᶠ i in l, N i < K i) :
    Tendsto (fun i => corrected (Q i) k R (N i) (K i) (M i) (J i)) l
      (𝓝 (force (rect P) t x y)) := by
  have v : ∀ᶠ i in l, (Q i).a ≤ (Q i).a*K i - (Q i).a*N i := by
    filter_upwards [h] with i m
    have q₀ := mul_le_mul_of_nonneg_left (show (N i:ℝ)+1 ≤ K i by exact_mod_cast m)
      (Q i).pos.le
    linarith
  have j := scale_down (measured_error (Q:=Q) g d p r s a b c) (fun i => (Q i).pos) v
  have z := scale_down (measured_error (Q:=Q) g d p r s e b c) (fun i => (Q i).pos) v
  have m := ((slope_limit (Q:=Q) f w d p r s a e b c h).add z).sub j
  rw [add_zero,sub_zero] at m
  refine m.congr fun i => ?_
  unfold slopePanel corrected
  ring

end YMCS.Marked.Stress
end
