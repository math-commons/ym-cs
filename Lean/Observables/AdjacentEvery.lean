import AdjacentHalf

/-!
# Every sufficiently fine lattice and every later pair of time counts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

open Strip.Cutoff Slab.Integrated
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
  {T₀ : Tower α prices g₂ k R x y} {q : ℝ}
  {E : Type} [AddCommGroup E] [Module ℂ E] {π₀ : Slab.V H →ₗ[ℂ] E}

variable {W : ℕ → ℕ → ℝ} {t₀ : ℕ → ℝ}


variable {T₁ : Tower α prices g₂ k R 2 2}
open Slab.AlongTime.Window (maximum)

open Torus.Bridge.Chart
variable {β : ℝ} {a₀ b₀ : ℕ} {o : Mesh S}

lemma long (p : 0 < t) (j : 0 < R) (S : ℝ) :
    ∀ᶠ o in Thin.meshes S R t, clip o + clip o ≤ size o 2 := by
  let L := cell (t*R) (2/t*(t*R)) (2/t*(t*R))
  have h : Tendsto thermalNode (Thin.meshes S R t) (𝓝 ((0:ℝ),L)) := tendsto_comap
  have u := h.fst_nhds.mul_const 4
  rw [zero_mul] at u
  filter_upwards [u.eventually_lt (tendsto_pi_nhds.mp h.snd_nhds 2) (mul_pos p j)] with o b
  have e : (4:ℝ) < size o 2 := (mul_lt_mul_iff_right₀ o.pos).mp b
  have r : 4 < size o 2 := by exact_mod_cast e
  unfold clip
  omega

lemma from_cut (g : 0 < g₂) (a : Thin.raw g₂ k (cut o) < C)
    (h : clip o + clip o ≤ m) (i : 0 < j) :
    Small (beta g₂ o.a) k (size o 0) (size o 1) m j C := by
  have p := beta_nn g (cut o)
  rw [Thin.raw,copies_eq g k _ (by decide : 0 < 2),inv_div,two_mul,
    div_lt_iff₀ (value_pos p ..)] at a
  exact small_of_double p ((cut o).sides 2).pos h a i

theorem uniform (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S) (p : 0 < t)
    (b : t ≤ 1) (u : (r:ℝ) < C) (w : Stable (Stress.rect P) r) :
    ∀ᶠ R in atTop, ∀ᶠ o in Thin.meshes S R t,
      ∀ m, size o 2 ≤ m → ∀ j, 0 < j →
        Small (beta g₂ o.a) k (size o 0) (size o 1) m j C := by
  obtain ⟨_,d,o,t₀,y⟩ := w
  have z := div_pos p two_pos
  filter_upwards [(Thin.reading_limit y o z (by linarith)).eventually
    (gt_mem_nhds (lt_of_le_of_lt (Nat.cast_le.mpr t₀) u)),eventually_gt_atTop 0] with R v j
  filter_upwards [long p j S, (cut_limit p R S).eventually
    ((Thin.raw_limit a q i j z).eventually (gt_mem_nhds v))] with l e h m d r g
  exact from_cut q h (e.trans d) g

#print axioms long
#print axioms from_cut
#print axioms uniform

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
