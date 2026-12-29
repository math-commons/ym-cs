import StripCutSpectrum
/-! Choose a single polynomial degree large enough for a whole finite set of lattice heights. The error is measured after the scalar subtraction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

def price (A B : ℕ) (c : ℝ) := count (dim 1 A B) * c

def approxTrace (β : ℝ) (k : ℤ) (A B : ℕ) (c : ℝ) (j m : ℕ) :=
  exp (-(m:ℝ)*price A B c) * signedSum β k.natAbs j (dim m A B)

lemma degree_limit (p : 0 ≤ β) (k : ℤ) (A B : ℕ) (c : ℝ) (u : 0 < m) :
    Tendsto (fun j => approxTrace β k A B c j m) atTop
      (𝓝 (exp (ShortTrace.normalized β k c (dim m A B)))) := by
  have h := (signed_limit p k (dim m A B)).const_mul (exp (-(m:ℝ)*price A B c))
  have e : count (dim m A B) = m * count (dim 1 A B) := by
    simpa using dim_size A B (m := 1) one_pos u
  rw [ShortTrace.normalized,e,exp_sub,exp_log (strict_trace _ p k).2,div_eq_mul_inv,
    mul_comm (Torus.Z (dim m A B) β k).re,← exp_neg]
  simpa only [approxTrace,price,neg_mul,mul_assoc] using h

def Accurate (β : ℝ) (k : ℤ) (A B : ℕ) (c : ℝ) (N : ℕ) (ε : ℝ) (j : ℕ) :=
  ∀ m : ℕ, 0 < m → m ≤ N → dist (approxTrace β k A B c j m)
    (exp (ShortTrace.normalized β k c (dim m A B))) < ε

theorem accurate_eventually (p : 0 ≤ β) (k : ℤ) (A B : ℕ) (c : ℝ) (N : ℕ) (q : 0 < ε) :
    ∀ᶠ j in atTop, Accurate β k A B c N ε j := by
  have h : ∀ᶠ j in atTop, ∀ m ∈ Icc 1 N, dist (approxTrace β k A B c j m)
      (exp (ShortTrace.normalized β k c (dim m A B))) < ε :=
    (eventually_all_finset _).mpr fun m b =>
      Metric.tendsto_nhds.mp (degree_limit p k A B c (mem_Icc.mp b).1) _ q
  exact h.mono fun _ e m b y => e m (mem_Icc.mpr ⟨b,y⟩)

def Reads (H : Panel) (β : ℝ) (k : ℤ) (A B j : ℕ) :=
  ∀ m : ℕ, 0 < m → (H.T ^ m).trace = (signedSum β k.natAbs j (dim m A B) : ℂ)

lemma Reads.exact (p : Reads H β k A B j) (u : 0 < m) (q : 0 < δ) (c : ℝ) :
    traceAt (weights H (price A B c) δ) (δ*m) = approxTrace β k A B c j m := by
  have r := (power_sum q H (price A B c) u).tsum_eq
  rw [p _ u,Complex.ofReal_re] at r
  exact r

theorem choose_degree (p : 0 ≤ β) (k : ℤ) (A B : ℕ) (c : ℝ) (N i : ℕ) (q : 0 < ε) :
    ∃ (j : ℕ) (H : Panel), i ≤ j ∧ Reads H β k A B j ∧ Accurate β k A B c N ε j := by
  obtain ⟨j,h,b⟩ := ((eventually_ge_atTop i).and (accurate_eventually p k A B c N q)).exists
  obtain ⟨H,y⟩ := signed_panel p j k.natAbs A B
  exact ⟨j,H,h,y,b⟩

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
