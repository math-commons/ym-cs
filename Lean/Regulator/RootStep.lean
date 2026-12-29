import RootStart
/-! Isolate the source to be bounded by lower Taylor degrees. The
definition subtracts the actual homogeneous transfer with a root gauge.
There is no hypothesis on the magnitude of the incoming top degree. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory
namespace RootGauge
variable {l : ℕ+} {M N : Shape} {r a b V : ℝ}
    (o x : Site (fine l M)) (A : Links (fine l M) (Row M))

open YMCS.AnalyticHistory.Powers
variable {β τ D Z : ℝ} {F : Field (fine l M) → ℝ} {B : Branch l M β τ F}
    {P : Potential l M} {S : EdgeRows l M}

variable {t : ℝ} (f : AngleSlot M) (e i : AngleSlot (fine l M))
open VacuumDensity Mixed
variable {p : ℕ} {K : ℝ}

def source (p : ℕ) (B : Branch l M β τ F) (S : EdgeRows l M) : Tensor M p :=
  fun u v => coeff p (β/l.val) B.output u v - applyAt S (coeff p β F) u v

def Sources (l : ℕ+) (τ r Z : ℝ) (p : ℕ) :=
  ∃ s V : ℝ, 0 < s ∧ 0 ≤ V ∧
    ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
      Inputs.Stage l τ n (fine l M) β C F → ∀ B : Branch l M β τ F,
      Solved τ M (β/l.val) (Schur.step l M τ C) B.output →
      ∀ {P S}, Representative B P S r (Z/l.val) → Radial s V (source p B S)

def Initial (l : ℕ+) (τ s V : ℝ) (p : ℕ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {F : Field M → ℝ},
    Inputs.Stage l τ 0 M β C F → Radial s V (coeff p β F)

lemma initial (hl : 2 ≤ l.val) (ht : 0 < τ) (hp : 0 < p) :
    ∃ s V : ℝ, 0 < s ∧ 0 ≤ V ∧ Initial l τ s V p := by
  obtain ⟨δ,d,h⟩ := per_depth hl ht
  obtain ⟨y,W,hy,hW,g⟩ := h 0
  let Z := W * (2 / ((y/(((p+1:ℕ):ℝ)+1))/(((p+1:ℕ):ℝ)+1)))^(p+1)
  have z : 0 ≤ Z := by unfold Z; positivity
  refine ⟨δ/(3*(p+1:ℝ)),Z,by positivity,z,?_⟩
  intro M β C F st
  exact of_decay d z (Mixed.decay (by omega) (Inputs.solved st) (by positivity) (g st (p+1)))

lemma absorb {U : ℝ} {T : Tensor N p} (a : Bounded t U T) (h : U ≤ K) :
    Bounded t K T := fun i => (a i).trans h

theorem step_bound (s : Representative B P S r (Z/l.val)) (g : Extension B r D)
    (hr : 0 < r) (hz : 0 ≤ Z) (hd : 0 ≤ D) (ht : 0 ≤ t) (d : t ≤ r/24)
    (hp : p ≤ 4) (hk : 0 ≤ K) (h : Bounded t K (coeff p β F))
    (small : factor l p r Z D ≤ 1/2)
    (h₀ : Bounded t (K/2) (source p B S)) :
    Bounded t K (coeff p (β/l.val) B.output) := by
  have q := h₀.add (transport s g hr hz hd ht d hp hk h)
  simp only [source,sub_add_cancel] at q
  exact absorb q (by linarith [mul_le_mul_of_nonneg_right small hk])

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
