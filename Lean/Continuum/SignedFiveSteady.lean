import SignedFiveCrowded
/-! Uniformity on compact rectangles of strictly positive periods. -/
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
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open Torus.Vacuum.Forest
variable {w₀ : ι → Index}

variable {η : ℝ} {S : Finset (Site N)}

variable {P : Mesh 1 → Prop} {K : ℝ}

def surround (L : Period) :=
  Set.Icc (fun i => L i / 4) (fun i => 2*L i)

lemma steady (h : L ∈ sizes) (v : ∀ X, X ∈ sizes → ∀ᶠ q : Mesh 1 in approach thermalNode X, P q) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ q : Mesh 1, q.a = a → lengths q ∈ surround L → P q := by
  let R (a : ℝ) (Y : Period) := ∀ q : Mesh 1, thermalNode q = (a,Y) → P q
  have e : ∀ X ∈ surround L, ∀ᶠ z : ℝ × Period in 𝓝 (0,X), R z.1 z.2 := by
    intro X u
    have m : X ∈ sizes :=
      fun i => lt_of_lt_of_le (div_pos (h i) (by norm_num)) (u.1 i)
    exact eventually_comap.mp (v _ m)
  have a : IsCompact (surround L) := isCompact_Icc
  filter_upwards [a.eventually_forall_of_forall_eventually e] with u z q t b
  exact z _ b q (by rw [← t]; rfl)

def adjusted (q : Mesh 1) (s : ℕ) (p : 2 ≤ s) : Mesh 1 :=
  {q with sides := dim s (q.sides 0).val (q.sides 1).val
          counts := by
            intro d
            have x := q.counts 0
            have y := q.counts 1
            fin_cases d <;> simp [dim,Torus.Bridge.Chart.length] <;> omega}

lemma adjusted_lengths (q : Mesh 1) (s : ℕ) (p : 2 ≤ s) (d : Axis) :
    lengths (adjusted q s p) d = if d = 2 then q.a*s else lengths q d := by
  have e (d : Axis) : max 1 (q.sides d).val = (q.sides d).val := max_eq_right (q.sides d).pos
  fin_cases d <;> simp [adjusted,lengths,dim,Torus.Bridge.Chart.length,e,
    max_eq_right (show 1 ≤ s by omega)]

end YMCS.Marked.Shell.LocalPhase
end
