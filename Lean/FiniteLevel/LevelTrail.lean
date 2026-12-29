import LevelCorridor
/-!
# Retained variation errors at the actual observation stop
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}


variable {G : Logs} {a : ℂ} {ρ : ℝ} {n : ℕ}

/-- The differences are taken after applying the remaining probability kernels.
The two endpoint equalities fix exactly which cap mass is being estimated. -/
def Trail (D : Data) (I J : Laws N) (α : ℕ → ℝ) (C : ℝ) (n : ℕ) :=
  J.mass = D.T n ∧ ∃ H : ℕ → DensitySpace N, H n = asDensity J ∧
    ‖asDensity I - H 0‖ ≤ exp (C*α 0) * (exp (-4*C*α 0) * D.T 0) ∧
    ∀ i, i < n → ‖H i - H (i+1)‖ ≤ exp (C*α i) * (D.h i * D.M i)

def exactLaw (l : ℕ+) (B : Schedule) (s : Shape3) (k j n : ℕ) :=
  observed l 1 k n (betaAt B j) (site B s j)

variable (r : Run B (k:ℕ) (n+j) s G a ρ)

theorem Run.observation (i : 2 ≤ k) (p : 32 ≤ B.ell) (e : B.ell = l.val)
    (w : 0 < n) {J : Laws (site B s j)}
    (h : Trail r.chain (exactLaw l B s k j n) J r.rate r.C n) :
    Thermal.Paid (exactLaw l B s k j n) J ((l.val:ℝ)^j*(3*ρ)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.ne'
  have q : n+1 ≤ n.succ+j := by omega
  obtain ⟨x,H,f,d,z⟩ := h
  refine ⟨_,_,n,_,_,r.witness i,q,r.step p q,?_,?_,x,H,f,d,z⟩
  · rw [mul_assoc,r.speed _ q,show n.succ+j-(n+1)=j by omega,e]
    ring
  unfold exactLaw
  rw [shared e,r.fine]

def AtStop (B : Schedule) (l : ℕ+) (k : ℕ) (s : Shape3) (j n : ℕ)
    (J : Laws (site B s j)) (ρ : ℝ) :=
  ∃ (G : Logs) (a : ℂ) (r : Run B k (n+j) s G a ρ),
    Trail r.chain (exactLaw l B s k j n) J r.rate r.C n

theorem AtStop.paid (i : 2 ≤ k) (p : 32 ≤ B.ell) (e : B.ell = l.val)
    (w : 0 < n) {J : Laws (site B s j)} (h : AtStop B l k s j n J ρ) :
    Thermal.Paid (exactLaw l B s k j n) J ((l.val:ℝ)^j*(3*ρ)) := by
  obtain ⟨_,_,r,t⟩ := h
  exact r.observation i p e w t

#print axioms Run.observation
#print axioms AtStop.paid

end YMCS.Level
