import RateVolume

/-!
# A single rate fitted at half height predicts all relative volumes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

open Five.Exterior.Counts.Crossover (longer)
variable {f : Mesh 1 → ℝ}

variable {G₁ H₁ : α → Mesh 1} {L₁ T₁ : α → ℕ}
variable {p q : ℝ}

open Torus.Bridge.Chart (dim)
variable {w : Mesh 1}

lemma Far.inverse (v : Far φ G H) :
    Tendsto (fun i => volumeAt (H i)/volumeAt (G i)) φ atTop := by
  have e : Tendsto (fun i => volumeAt (G i)/volumeAt (H i)) φ (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨v,.of_forall fun _ => div_pos (volume_pos _) (volume_pos _)⟩
  simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp e

def predicted (G H : α → Mesh 1) (i : α) :=
  Real.exp (-(Real.log 2 * (volumeAt (H i) / volumeAt (G i))))

lemma predicted_limit (v : Tendsto (fun i => volumeAt (H i)/volumeAt (G i)) φ (𝓝 z)) :
    Tendsto (predicted G H) φ (𝓝 ((1/2:ℝ)^z)) := by
  have x : (1/2:ℝ)^z = Real.exp (-(Real.log 2*z)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2),one_div,Real.log_inv,neg_mul]
  rw [x]
  exact (v.const_mul _).neg.rexp

theorem Regular.predict (r : Regular V f m)
    (g : Scale (↑V) G L) (w : Scale (↑V) H T)
    (e : ∀ᶠ i in (V:Filter α), (H i).a = (G i).a)
    (u : Row V G f a) (v : Row V H f b) (y : a j = 1/2) :
    Tendsto (predicted G H) (↑V) (𝓝 (b j)) := by
  rcases cases_volume g w e with x|x|⟨_,z,s,p⟩
  · have h := (r.separate g w e x u v j).resolve_left (by rw [y];norm_num)
    rw [h]
    exact tendsto_exp_neg_atTop_nhds_zero.comp
      (x.inverse.const_mul_atTop (Real.log_pos (by norm_num : (1:ℝ) < 2)))
  · have h := (r.separate w g (e.mono fun _ t => t.symm) x v u j).resolve_right
      (by rw [y];norm_num)
    rw [h]
    simpa only [Real.rpow_zero] using (predicted_limit (G:=G) (H:=H) (z:=0) x)
  rw [u.comparable v s p,powered,y]
  exact predicted_limit p.2.2

#print axioms Far.inverse
#print axioms predicted_limit
#print axioms Regular.predict

end YMCS.Marked.Corner.Clover.Rate
