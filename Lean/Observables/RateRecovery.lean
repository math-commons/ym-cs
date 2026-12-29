import RateReplicas

/-!
# Recover the absolute bulk-normalized partition from d raw partition values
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {r : ℕ} {h : Model l r n F ψ R₀} {p₀ i₀ : Fin n} {R : Fin n → StateWord}
open Periodic (RealTest regulator)
variable {D : RealTest h.S p₀ R} {q₀ : Fin n → ℝ}
variable {A₀ : Fin d → ℝ≥0} {C₀ : Fin n → ℝ → ℝ}
variable {W : α → Mesh 1}

variable {J₀ : α → ℂ} {x₀ : StateWord}
variable {O : α → Observation 1 m} {ξ : Locations m} {u₀ : Period}
variable (P : Parameters d D)

open Periodic (expandAt tiled firstVolume)
open Discrete (number from_bind bind_limit)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Five.Exterior.Counts (Thermodynamic)
variable {μ : ℝ} {w : Mesh 1}

open Five.Exterior.Counts.Crossover (level count longer_volume)
variable {U₀ : Fin d → ℝ}

variable {u v z₁ : α → ℝ} {B C : ℝ → Fin m → ℝ}

open Asymptotics

variable {f₁ : Mesh 1 → ℝ} {p₁ : Fin n} {R₁ : Fin n → StateWord}

open Five.Exterior.Counts (excessAt)
open Five.Exterior.Counts.Crossover (ListBound)

def recover (l : ℕ) (p : 0 < d) (w : Mesh 1) :=
  (decode (fun j : Fin d => replica l w (Nat.succ_pos j.val)) ⟨0,p⟩)⁻¹

lemma replica_limit (g : Family V G l L d σ A₀) (p : 0 < d) (j : Fin d) :
    Tendsto (fun i => replica l (G i) (Nat.succ_pos j.val)) (↑V)
      (𝓝 (moments (normalized A₀) j)) := by
  rw [normalized_moment]
  simp only [replica_ratio]
  exact (g.limits _ _ (g.scale.longer (Nat.succ_pos j.val))).2.div
    ((g.limits _ _ g.scale.self).2.pow _) (pow_ne_zero _ (curve_pos g.list p).ne')

lemma recover_limit (g : Family V G l L d σ A₀) (p : 0 < d) :
    Tendsto (fun i => recover l p (G i)) (↑V) (𝓝 (curve A₀ 1)) := by
  have b := ((decode_cont d).tendsto _).comp (tendsto_pi_nhds.mpr (replica_limit g p))
  rw [(normalized_sorted g p).decode] at b
  have y := tendsto_pi_nhds.mp b ⟨0,p⟩
  rw [normalized,g.list.2 _ rfl,NNReal.coe_one,one_div] at y
  have x := y.inv₀ (inv_ne_zero (curve_pos g.list p).ne')
  rw [inv_inv] at x
  exact x

theorem recover_bulk (u : Least l d) (p : 0 < d) (g : Scale φ G L) :
    Tendsto (fun i => recover l p (G i) - bulkWeight l (G i)) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨_,w⟩ := u.domain
  obtain ⟨_,a⟩ := Family.build (g.refine v) w
  simpa only [sub_self] using (recover_limit a p).sub (a.limits _ _ a.scale.self).2

def measured (D : RealTest h.S p₀ R) (i : Fin n) (p : 0 < d) (w : Mesh 1) :=
  recover l p w * D.decode (components D (sample l w)) i

theorem measured_limit (u : Least l d) (p : 0 < d) (D : RealTest h.S p₀ R) (i : Fin n)
    (g : Scale φ G L) :
    Tendsto (fun s => measured D i p (G s) - measure D i (G s)) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨_,_,e⟩ := read_scale (g.refine v) h
  have b := tendsto_pi_nhds.mp ((D.cont.tendsto _).comp (e.sample D)) i
  have a := (recover_bulk u p (g.refine v)).mul b
  simp only [zero_mul,sub_mul] at a
  exact a

#print axioms replica_limit
#print axioms recover_limit
#print axioms recover_bulk
#print axioms measured_limit

end YMCS.Marked.Corner.Clover.Rate
