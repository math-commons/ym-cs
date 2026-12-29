import SignedFiveClockRead
/-! A single linear stopping order for the marked and pure comparisons. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

lemma enough_slots (h : L ∈ sizes) (p : 0 < w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      4*(w*blocks δ q) ≤ lengthT q := by
  let y := L 2/(8*w)
  have u : 0 < y := div_pos (h 2) (by positivity)
  have g : (4*w:ℝ)*y < L 2 := by
    rw [show (4*w:ℝ)*y = L 2/2 by unfold y; field_simp; ring]
    exact half_lt_self (h 2)
  have e := (physicalArm h 2).reaches.sub
    ((block_length (r:=id) (spacing L) u).const_mul (4*w:ℝ))
  refine ⟨y,u,?_⟩
  filter_upwards [e.eventually (lt_mem_nhds (sub_pos.mpr g))] with q z
  have v := (sub_pos.mp z).le
  change 4*w*(q.a*(blocks y q:ℝ)) ≤ q.a*(lengthT q:ℝ) at v
  rw [mul_left_comm] at v
  have b := le_of_mul_le_mul_left v q.pos
  rw [← Nat.mul_assoc]
  exact_mod_cast b

def SiteOrders (k : ℤ) (l c : ℝ) (w j d : ℕ) (q : Mesh 1) :=
  ∀ (u : Site q.sides → Probe) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
    (∀ x, Signal w t (u x)) → ∀ A : Finset (Site q.sides), A.Nonempty → A.card ≤ d →
    readout (beta 1 q.a) k q.sides (line A (clockIndex 0) u) ≤ (q.a^j)^A.card

theorem at_depth (h : 4*(w*d) ≤ lengthT q) (a : Fund k q)
    (e : Echoes k l c w (j+1+1) q) (p : 0 < w) : SiteOrders k l c w j d q := by
  intro u t b g A v z
  rw [← clock_read _ _ _ _ (Nat.zero_le _)]
  exact arbitrary_sites a e p b _ _ (fun x _ => g x)
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z)).trans h) v

end YMCS.Marked.Shell.LocalPhase
end
