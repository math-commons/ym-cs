import SignedFiveMidpoint
/-! Normalize at a spacing equal to the reciprocal of the integer reference count. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

def hubBeta (q : Mesh 1) := 4*scaleCount q

lemma hub_in (q : Mesh 1) : hubBeta q ∈ betaCell q := by
  unfold hubBeta betaCell leftEnd rightEnd
  exact ⟨by linarith,by linarith⟩

def hubGrid (q : Mesh 1) := regrid q (hubBeta q) (hub_in q)
def hubObs (x : Observation 1 n) := replaceGrid x (hubBeta x.grid) (hub_in x.grid)
def ExactCount (q : Mesh 1) := q.a = (scaleCount q)⁻¹

lemma hub_exact (q : Mesh 1) : ExactCount (hubGrid q) := by
  have p := count_positive q
  change 4/(4*scaleCount q) = _
  change _ = (scaleCount q)⁻¹
  field_simp

lemma hub_beta (q : Mesh 1) : beta 1 (hubGrid q).a = hubBeta q :=
  re_beta (hub_in q)

lemma hub_limit (L : Period) :
    Tendsto hubGrid (approach thermalNode L) (approach thermalNode L) :=
  respace (L:=L) (Q:=id) (u₁:=hubBeta) tendsto_id hub_in

set_option maxHeartbeats 800000 in
lemma hub_observation (X : Samples n) :
    Tendsto hubObs (approach fieldNode X) (approach fieldNode X) :=
  by
  apply tendsto_def.mpr
  intro s e
  have h₀ : ∀ᶠ o : Observation 1 n in approach fieldNode X, o ∈ s := e
  exact (all_obs h₀).mono fun o y => y _ (hub_in o.grid)

def moveFactor (q : Mesh 1) (n : ℕ) : ℂ := (↑((hubGrid q).a / q.a : ℝ) : ℂ) ^ (4*n)

lemma move_one (t₀ : Tendsto Q G₁ (approach thermalNode L)) (n : ℕ) :
    Tendsto (fun i => moveFactor (Q i) n) G₁ (𝓝 1) := by
  have a := grid_factor (u₁:=fun i => hubBeta (Q i)) t₀ (fun i => hub_in (Q i))
  simpa only [moveFactor,hubGrid,Complex.ofReal_one,one_pow] using (a.ofReal.pow (4*n))

lemma move_scale (q : Mesh 1) (n : ℕ) :
    moveFactor q n * microScale (hubBeta q)^n = microScale (beta 1 q.a)^n := by
  rw [moveFactor,pow_mul,← mul_pow,← hub_beta,microScale,microScale,beta,beta,mul_one,mul_one]
  have p := (hubGrid q).pos
  have a := q.pos
  push_cast
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr p.ne',Complex.ofReal_ne_zero.mpr a.ne']

end YMCS.Marked.Shell.LocalPhase
end
