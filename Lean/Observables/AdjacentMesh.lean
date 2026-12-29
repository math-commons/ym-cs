import AdjacentSignedUpper

/-!
# A raw two-time inequality with a freely chosen increment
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

def AtMesh (g : ℝ) (k : ℤ) (o : Mesh S) (j : ℕ) (C : ℝ) :=
  Small (beta g o.a) k (size o 0) (size o 1) (size o 2) j C

lemma beta_nn (g : 0 < g₂) (o : Mesh S) : 0 ≤ beta g₂ o.a :=
  (div_pos (by norm_num) (mul_pos o.pos g)).le

lemma physical_eq (g : 0 < g₂) (k : ℤ) (o : Mesh S) :
    exp (physicalLog g₂ k o) = value (beta g₂ o.a) k (size o 0) (size o 1) (size o 2) := by
  rw [value,dimension,physicalLog,exp_log (strict_trace _ (beta_nn g _) k).2]

lemma copies_eq (g : 0 < g₂) (k : ℤ) (o : Mesh S) (v : 0 < n) :
    rawMoment g₂ k o n =
      value (beta g₂ o.a) k (size o 0) (size o 1) (n*size o 2) /
      value (beta g₂ o.a) k (size o 0) (size o 1) (size o 2)^n := by
  rw [rawMoment,dif_pos v,exp_sub,exp_nat_mul,physical_eq g,physical_eq g]
  change value _ _ (1 * size o 0) (1 * size o 1) (n * size o 2) / _ = _
  rw [one_mul,one_mul]
  rfl

lemma AtMesh.power (g : 0 < g₂) (u : 0 < j) (c : 0 ≤ C)
    (a : AtMesh g₂ k o j C) (v : 0 < n) : 1 ≤ C^n * rawMoment g₂ k o n := by
  rw [copies_eq g k o v,← mul_div_assoc,one_le_div (pow_pos (value_pos (beta_nn g o) ..) _)]
  exact Small.copies (beta_nn g o) (o.sides 2).pos u c a v

theorem doubled (g : 0 < g₂) (a : Thin.raw g₂ k o < C) (u : 0 < j) :
    AtMesh g₂ k (replicateSides (timeCopies 2) o) j C := by
  have p := beta_nn g o
  rw [Thin.raw,copies_eq g k o (by decide : 0 < 2),inv_div,two_mul,
    div_lt_iff₀ (value_pos p ..)] at a
  change Small (beta g₂ o.a) k (1*size o 0) (1*size o 1) (2*size o 2) j C
  rw [one_mul,one_mul,two_mul]
  exact small_of_double p (o.sides 2).pos le_rfl a u

#print axioms beta_nn
#print axioms physical_eq
#print axioms copies_eq
#print axioms AtMesh.power
#print axioms doubled

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
