import AdjacentExact
import ThinOccupancy
import BulkBoxPrice

/-!
# Exact inequalities on the untruncated signed lattice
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

def value (β : ℝ) (k : ℤ) (a b m : ℕ) :=
  (Torus.Z (dim m a b) β k).re

def Small (β : ℝ) (k : ℤ) (a b m j : ℕ) (C : ℝ) :=
  value β k a b m ^ (m+j) < C^j * value β k a b (m+j)^m

lemma value_pos (p : 0 ≤ β) (k : ℤ) (a b m : ℕ) : 0 < value β k a b m :=
  (strict_trace _ p k).2

lemma panels (p : 0 ≤ β) (k : ℤ) (a b : ℕ) :
    ∃ G : ℕ → Strip.Cutoff.Panel, ∀ m, 0 < m →
      Tendsto (fun i => total (G i) m) atTop (𝓝 (value β k a b m)) := by
  choose H e using fun i => signed_panel p i k.natAbs a b
  refine ⟨H,fun m u => (signed_limit p k (dim m a b)).congr fun i => ?_⟩
  rw [total,e i m u,Complex.ofReal_re]

lemma Pass.copies (a : Pass H m j C) (p : 0 < m) (u : 0 < j) (b : 0 ≤ C)
    (w : 0 < n) : total H m ^ n ≤ C^n * total H (n*m) := by
  have v : 0 < maximum H m := pow_pos (live a.1 p) m
  have r : total H m ≤ C * maximum H m := (Thin.share_iff b p v).mp (a.share p u b)
  refine (pow_le_pow_left₀ a.1.le r n).trans ?_
  rw [mul_pow,maximum,← pow_mul,Nat.mul_comm m n]
  exact mul_le_mul_of_nonneg_left (Thin.principal_lower _ (mul_pos w p)) (pow_nonneg b _)

theorem Small.copies (p : 0 ≤ β) (i : 0 < m) (u : 0 < j) (b : 0 ≤ C)
    (h : Small β k a₀ b₀ m j C) (w : 0 < n) :
    value β k a₀ b₀ m ^ n ≤ C^n * value β k a₀ b₀ (n*m) := by
  obtain ⟨G,y⟩ := panels p k a₀ b₀
  have s := y _ i
  apply le_of_tendsto_of_tendsto (s.pow n) ((y _ (mul_pos w i)).const_mul (C^n))
  filter_upwards [s.eventually (lt_mem_nhds (value_pos p ..)),
    (s.pow (m+j)).eventually_lt (((y _ (add_pos i u)).pow m).const_mul (C^j)) h] with l e z
  exact (show Pass (G l) m j C from ⟨e,z.le⟩).copies i u b w

#print axioms value_pos
#print axioms panels
#print axioms Pass.copies
#print axioms Small.copies

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
