import SignedFivePureShift
import SignedFivePickColour
/-! A test may force failures at prescribed sites with no separation or alignment. -/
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

def forcesAt (S : Finset (Site N)) (f : Probe) (t : ℝ) :=
  ∀ U : Field N, f.f (input U) ≠ 0 → ∀ z ∈ S, slide z U ∈ alarm N 1 t

def simpleTile (N : Shape) (t : ℝ) :=
  tileProbe N (radius 0) 1 (by decide) t

theorem dominates_cells (β : ℝ) (w : forcesAt S f t) {A : Finset (Site N)} (b : A ⊆ S)
    {y : ColourCode} (e : ∀ j : A, anchorSite N (radius 0) (home j.val) + tint N y = j.val) :
    readout β 0 N f ≤ readout β 0 N
      (cluster (radius 0) (fun j : A => home j.val) (fun _ => simpleTile N t) univ) := by
  apply pure_shift _ _ _ (tint N y)
  intro U
  by_cases v : f.f (input U) = 0
  · rw [v]
    exact (cluster (radius 0) (fun j : A => home j.val) (fun _ => simpleTile N t) univ).pos _
  refine (f.hi _).trans_eq ?_
  symm
  apply prod_eq_one
  intro j _
  have q := test_alarm (r:=0) (m:=1) (by decide) t (slide (tint N y) U)
    (fun j : A => home j.val) j
  rw [slide_twice,e j,if_pos (w U v _ (b j.property))] at q
  exact q

theorem pure_sites (a : Orders 0 0 c l j d q) (g : BigEnough q.sides)
    (p : 0 < d) (b : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    {S : Finset (Site q.sides)} (u : colours*d ≤ S.card) (w : forcesAt S f t) :
    readout (beta 1 q.a) 0 q.sides f ≤ (q.a^j)^d := by
  obtain ⟨A,y,z,r,v,e⟩ := pick_colour g u
  have m : (univ : Finset A).card = d := by rw [card_univ,Fintype.card_coe,r]
  have h := v.certifies (m:=1) (by decide) t (fun i => (by decide : 1+1 ≤ 11).trans (g i))
  have x := a A _ _ _ b h univ (card_pos.mp (m.symm ▸ p)) m.le
  rw [m] at x
  exact (dominates_cells _ w z e).trans x

end YMCS.Marked.Shell.LocalPhase
end
