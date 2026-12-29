import StripCutWordBandEdgeSum
/-! One, two and three free transfer links are genuine signed normalized measurements at the same cutoff as all four physical separations. -/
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
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

def lattice (β : ℝ) (k : ℤ) (j : ℕ) (u : Word A B d) (m s t : ℕ) :=
  (approxWord β k j u u (m+(4*s-1-t)) t).re

lemma Frame.edge (e : Frame β k j u H P) (m : ℕ) {t : ℕ} (a : t ≤ 4*s-1) (r : 0 < s) :
    lattice β k j u m s t = edgeSum H P m s t / den H d m (s-1) s := by
  have b : size d (m+3*s+1) (s-1+1) = size d (m+(4*s-1-t)+1) (t+1) := by
    unfold size
    omega
  rw [lattice,approxWord,← e.match_word,den,b,e.read _ (size_pos _ _ _),Complex.ofReal_re,
    reflected_real,← Complex.ofReal_div,orient_real,Complex.ofReal_re,edge_trace]

lemma lattice_response (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u : Word A B d) (m : ℕ)
    (a : 0 ≤ δ) (c : 0 < K) (h : 2*K ≤ (s:ℝ)) (r : 0 < s) :
    let F := lattice β k j u m s
    response s δ K (F 0) (F 1) (F 2) ≤
    exp (8*K) * (F (2*s-1) + F (4*s-1) - 2*F (3*s-1)) := by
  obtain ⟨H,P,e⟩ := frame_exists p k j u
  dsimp only
  rw [e.edge m (by omega : 0 ≤ 4*s-1) r,e.edge m (by omega : 1 ≤ 4*s-1) r,
    e.edge m (by omega : 2 ≤ 4*s-1) r,e.edge m (by omega : 2*s-1 ≤ 4*s-1) r,
    e.edge m (le_refl (4*s-1)) r,e.edge m (by omega : 3*s-1 ≤ 4*s-1) r]
  simp only [div_eq_inv_mul,response_scale,← mul_add,mul_left_comm (2:ℝ) (den H d m (s-1) s)⁻¹,
    ← mul_sub,mul_left_comm (exp (8*K)) (den H d m (s-1) s)⁻¹]
  exact mul_le_mul_of_nonneg_left (sum_response P m a c h r) (inv_nonneg.mpr (e.pos p _ _ _).le)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
