import LevelTubeBack
/-!
# Uniform stationary contraction for the selected real branch
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}

open YMCS.Descent
open Assembly.Moving

def Gentle (l : ℕ+) (τ : ℝ) := ∃ R₀ c, 0 ≤ R₀ ∧ 0 ≤ c ∧ c ≤ 1/8 ∧ Smooth l τ R₀ c

theorem gentle (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val → Gentle l τ := by
  obtain ⟨μ,D,u,w,a⟩ := four_G ht
  obtain ⟨γ,Z,p,z,g⟩ := Assembly.Smoothing.MatrixData.Axial.uniform_links ht w.le
  refine ⟨8*Z,?_⟩
  intro l o hl big
  have hl' : 2 ≤ l.val := by omega
  have e := lt_min p u
  have f : FaceTest l τ (min γ μ) D := Criterion.face_cut (min_le_right _ _) (a l o hl)
  have y : Smooth l τ (min γ μ) (Z/l.val) := g hl' e (min_le_left _ _) f
  have pos : 0 < (l.val : ℝ) := by exact_mod_cast l.prop
  exact ⟨_,_,e.le,by positivity,(div_le_iff₀ pos).mpr (by linarith),y⟩

def Contracts (P : Plan l τ) (h : ℝ) : Prop :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
    {n : ℕ} {G : Dens (fine l M)} {F : Dens M} {B : Branch l M β τ A}
    {E : Branch l M β τ (candidate n P.t β A G)},
    P.Has n (fine l M) β C A G → KernelAt P n G F B E →
    ∀ {x : ℝ}, 0 < x → x ≤ h → ∀ {v : Space M}, ‖v‖ ≤ x →
      Contract l M x (E.center (lift v))

theorem contracts (P : Plan l τ) (hl : 2 ≤ l.val) (ht : 0 < τ) (j : Gentle l τ) :
    ∃ h, 0 < h ∧ Contracts P h := by
  obtain ⟨R₀,c,o,p,k,sm⟩ := j
  obtain ⟨h,z,g⟩ := proxy_frame hl ht P.core.rate P.core.cost P.core.width P.core.pos o p k
  refine ⟨h,z,?_⟩
  intro M β C A n G F B E old hx x m y v i
  exact (g (Route.ends P.hr P.hw old).1 (P.core.disk old) hx
    (sm (Inputs.reached P.hr P.hw old) B) m y i).2.2

#print axioms gentle
#print axioms contracts

end YMCS.Level.PureGuard
