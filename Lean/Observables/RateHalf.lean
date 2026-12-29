import RateCrossing

/-!
# A bounded crossing reaches the prescribed level without finite-mesh monotonicity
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

theorem Reaches.half (r : Reaches V G f m) (p : Regular V f m)
    (v : Tendsto (fun i => (G i).a) (↑V) (𝓝 0))
    (e : ∀ᶠ i in (V:Filter α), BddAbove (above f j (G i))) :
    ∃ b, Row V (lastBox f j G) f b ∧ b j = 1/2 := by
  have g := cube_scale v (r.late v e)
  obtain ⟨b,u⟩ := p.rows g
  obtain ⟨T,_,y⟩ := r.high v j
  have t := (e.and y).mono fun i h => brackets h.1 ⟨T i,h.2⟩
  have z := u.extract g (next_peer g)
  rw [show powered b 1 = b by funext; simp [powered]] at z
  exact ⟨b,u,le_antisymm
    (le_of_tendsto (tendsto_pi_nhds.mp z j) (t.mono fun _ q => q.2))
    (ge_of_tendsto (tendsto_pi_nhds.mp (u.here g) j) (t.mono fun _ q => q.1.le))⟩

lemma index_top (g : Scale φ G L) : Tendsto L φ atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [g.spacing.eventually (gt_mem_nhds zero_lt_one),
    g.diverge.eventually (eventually_ge_atTop (n:ℝ))] with i a b
  exact Nat.cast_le (α:=ℝ) |>.mp
    (b.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) a.le))

lemma large_cubes (g : Scale (↑V) G L)
    (e : ∀ᶠ i in (V:Filter α), ¬ BddAbove (above f j (G i))) :
    ∃ T, Scale (↑V) (cubesAt G T) (fun i => T i+1) ∧ Far (↑V) G (cubesAt G T) ∧
      ∀ᶠ i in (V:Filter α), T i ∈ above f j (G i) := by
  have b : ∀ᶠ i in (V:Filter α), ∃ t, t ∈ above f j (G i) ∧ L i * L i < t :=
    e.mono fun i p => not_bddAbove_iff.mp p (L i * L i)
  let T (i) := if h : ∃ t, t ∈ above f j (G i) ∧ L i * L i < t then h.choose else 0
  have w : ∀ᶠ i in (V:Filter α), T i ∈ above f j (G i) ∧ L i * L i < T i := by
    filter_upwards [b] with i p
    simp only [T,dif_pos p]
    exact p.choose_spec
  have d : Outgrows (↑V) L T := by
    intro n
    filter_upwards [w,(index_top g).eventually (eventually_ge_atTop n)] with i h v
    exact (Nat.mul_le_mul_right _ v).trans_lt h.2
  have y : Tendsto (fun i => (G i).a*T i) (↑V) atTop :=
    tendsto_atTop_mono' _ ((d 1).mono fun i v => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega)) (G i).pos.le) g.diverge
  have s := cube_scale g.spacing y
  exact ⟨T,s,far_of_outgrows (fun n => (d n).mono fun _ h => Nat.lt_succ_of_lt h)
    g s,w.mono fun _ h => h.1⟩

#print axioms Reaches.half
#print axioms index_top
#print axioms large_cubes

end YMCS.Marked.Corner.Clover.Rate
