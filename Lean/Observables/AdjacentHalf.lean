import AdjacentShapes

/-!
# Halving an odd or even time count without changing the limiting spatial square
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

def clip (o : Mesh S) := max 2 (size o 2 / 2)

def cut (o : Mesh S) : Mesh S :=
  ⟨o.a,o.pos,fun i => if i = 2 then ⟨clip o,by unfold clip;omega⟩ else o.sides i,
    fun i => by split;exact le_max_left _ _;exact o.counts i,o.ref,o.ref_count,o.nearest⟩

lemma cut_size (o : Mesh S) :
    size (cut o) 0 = size o 0 ∧ size (cut o) 1 = size o 1 ∧ size (cut o) 2 = clip o :=
  ⟨rfl,rfl,rfl⟩

lemma cut_bound (o : Mesh S) :
    lengths o 2 / 2 - o.a ≤ lengths (cut o) 2 ∧
      lengths (cut o) 2 ≤ lengths o 2 / 2 + 2 * o.a := by
  change o.a * size o 2 / 2 - o.a ≤ o.a * clip o ∧
    o.a * clip o ≤ o.a * size o 2 / 2 + 2 * o.a
  have e : (size o 2:ℝ) ≤ 2 * clip o + 2 := by
    exact_mod_cast (show size o 2 ≤ 2 * clip o + 2 by unfold clip;omega)
  have f : 2 * (clip o:ℝ) ≤ size o 2 + 4 := by
    exact_mod_cast (show 2 * clip o ≤ size o 2 + 4 by unfold clip;omega)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left e o.pos.le]
  linarith only [mul_le_mul_of_nonneg_left f o.pos.le]

lemma cut_limit (p : 0 < t) (R S : ℝ) :
    Tendsto cut (Thin.meshes S R t) (Thin.meshes S R (t/2)) := by
  let L := cell (t*R) (2/t*(t*R)) (2/t*(t*R))
  have h : Tendsto thermalNode (Thin.meshes S R t) (𝓝 ((0:ℝ),L)) := tendsto_comap
  have u := h.fst_nhds
  have s := tendsto_pi_nhds.mp h.snd_nhds
  apply tendsto_comap_iff.mpr
  refine u.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  dsimp only
  rw [show 2/(t/2)*(t/2*R) = 2/t*(t*R) by field_simp]
  fin_cases i
  · exact s 0
  · exact s 1
  have e : Tendsto (fun o : Mesh S => lengths o 2) (Thin.meshes S R t) (𝓝 (t*R)) := s 2
  have a := (e.div_const 2).sub u
  have b := (e.div_const 2).add (u.const_mul 2)
  rw [sub_zero,show t*R/2 = t/2*R by ring] at a
  rw [mul_zero,add_zero,show t*R/2 = t/2*R by ring] at b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le a b (fun o => (cut_bound o).1)
    (fun o => (cut_bound o).2)

#print axioms cut_size
#print axioms cut_bound
#print axioms cut_limit

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
