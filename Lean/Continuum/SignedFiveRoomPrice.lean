import SignedFiveRoomGrid
/-! The constants apply simultaneously to every number of cells allowed by the total length. -/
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

variable {q : Mesh 1}

def Funded (k : ℤ) (r : ℕ) (δ C D E : ℝ) (q : Mesh 1) :=
  TripleRate (beta 1 q.a) k r (blocks δ q) (q.sides 2).val (q.sides 0).val (q.sides 1).val C D E

def Space (r i n : ℕ) (N : Shape) := ∀ d, RoomFor r i n (N d).val

theorem funded (k : ℤ) (r : ℕ) (p : 0 < δ) (h : L ∈ sizes) :
    ∃ C D E : ℝ, 0 < C ∧ 0 < D ∧ 0 < E ∧
      ∀ᶠ q : Mesh 1 in approach thermalNode L, Funded k r δ C D E q := by
  let A := physicalArm h 0
  let S := physicalArm h 2
  let U := commonArm r L p
  obtain ⟨C,c,x⟩ := rate_on_arms (physicalArm h 1) A S k r p
  obtain ⟨D,d,y⟩ := rate_on_arms A S U k r p
  obtain ⟨E,e,z⟩ := rate_on_arms S U U k r p
  exact ⟨C,D,E,c,d,e,x.and (y.and z)⟩

theorem Funded.run (p : Funded k r δ C D E q)
    (c : 0 < C) (d₀ : 0 < D) (e : 0 < E) (b : Space r (blocks δ q) n q.sides)
    (v : laid r 1 q.sides P f n t)
    (y : ∀ g j u, 0 < j → P g j u →
      readout (beta 1 q.a) k (board r (blocks δ q)) (fill r (blocks δ q) g) ≤
        exp (((2*blocks δ q:ℕ):ℝ)^3 * (B*u+j*H))) :
    readout (beta 1 q.a) k q.sides f ≤ exp (B*t+n*loadPrice (blocks δ q) H E D C) := by
  have a := room_grid (beta_pos q).le (blocks_pos δ q) c.le d₀.le e.le p v
    (b 2) (b 0) (b 1) y
  rw [identity_dim] at a
  exact a

end YMCS.Marked.Shell.LocalPhase
end
