import RateDecoder

/-!
# Recover each entry at one spatial size by integer stretches in time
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

structure Row (V : Ultrafilter α) (G : α → Mesh 1) (f : Mesh 1 → ℝ) (a : Fin m → ℝ) :
    Prop where
  sorted : Sorted a
  read : ∀ {L H z}, Scale (↑V) G L → Peer (↑V) G H L z → 0 < z ∧
    Tendsto (fun i => f (H i)) (↑V) (𝓝 (∑ j, (a j)^z))

def estimate (m : ℕ) (f : Mesh 1 → ℝ) (w : Mesh 1) : Fin m → ℝ :=
  decode (fun i => f (longer w (Nat.succ_pos i.val)))

lemma Row.at_one (p : Row V G f a) (g : Scale (↑V) G L) :
    Tendsto (fun i => f (G i)) (↑V) (𝓝 (∑ j, a j)) := by
  simpa only [Real.rpow_one] using (p.read g g.self).2

lemma Row.stretch (p : Row V G f a) (g : Scale (↑V) G L)
    (v : Peer (↑V) G H L z) (t : ℕ) (u : 0 < t) :
    Tendsto (fun i => f (longer (H i) u)) (↑V) (𝓝 (∑ j, (a j ^ z)^t)) := by
  have x := v.1.longer u
  have c : Peer (↑V) G (fun i => longer (H i) u) L (z*t) := by
    refine ⟨x.1,(x.2.1.and v.2.1).mono fun _ r => r.1.trans r.2,?_⟩
    refine (v.2.2.mul_const (t:ℝ)).congr fun i => ?_
    have y := Five.Exterior.Counts.Crossover.longer_volume (H i) u
    rw [← y,mul_comm,div_mul_div_cancel₀ (volume_pos (H i)).ne']
  have w (j) : (a j)^(z*t) = (a j^z)^t := by
    rw [Real.rpow_mul (p.sorted.unit _).1,Real.rpow_natCast]
  simpa only [w] using (p.read g c).2

theorem Row.extract (p : Row V G f a) (g : Scale (↑V) G L) (v : Peer (↑V) G H L z) :
    Tendsto (fun i => estimate m f (H i)) (↑V) (𝓝 (powered a z)) := by
  have b := p.sorted.powered (p.read g v).1
  have y : Tendsto (fun i => fun j : Fin m => f (longer (H i) (Nat.succ_pos j.val)))
      (↑V) (𝓝 (moments (powered a z))) :=
    tendsto_pi_nhds.mpr fun j => p.stretch g v _ (Nat.succ_pos j.val)
  have h := ((decode_cont m).tendsto _).comp y
  rw [b.decode] at h
  exact h

lemma Row.here (p : Row V G f a) (g : Scale (↑V) G L) :
    Tendsto (fun i => estimate m f (G i)) (↑V) (𝓝 a) := by
  simpa only [show powered a 1 = a by funext; simp [powered]] using p.extract g g.self

#print axioms Row.at_one
#print axioms Row.stretch
#print axioms Row.extract
#print axioms Row.here

end YMCS.Marked.Corner.Clover.Rate
