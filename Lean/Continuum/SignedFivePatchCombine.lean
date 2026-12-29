import SignedFivePatchSites
/-! Combine the additional weights and the alarm weights, including coincident sites. -/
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

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {u₂ : Site N → Probe}

lemma joint_patch (g : ∀ i ∈ S, PatchSignal w m t (u₁ i)) (h : ∀ i ∈ E, block (w-1) 2 (u₂ i))
    (i : Site N) : block (w-1) 2 (jointSite S E u₁ u₂ i) := by
  intro U V e
  simp only [jointSite]
  congr 1
  · split
    next a => rw [(g i a).local_time U V e]
    rfl
  split
  next a => rw [h i a U V e]
  rfl

lemma patch_joint_signal (g : ∀ i ∈ S, PatchSignal w m t (u₁ i)) (h : ∀ i ∈ E, block (w-1) 2 (u₂ i))
    (i : Site N) (a : i ∈ S) : PatchSignal w m t (jointSite S E u₁ u₂ i) := by
  refine ⟨joint_patch g h i,fun N U v => (g i a).fire _ _ (fun e => v ?_)⟩
  simp only [jointSite,if_pos a,e,zero_mul]

def PatchOrders (q : Mesh 1) (k : ℤ) (w j d m : ℕ) (l c : ℝ) :=
  ∀ (u v : Site q.sides → Probe) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
    (∀ i, PatchSignal w m t (u i)) → ∀ E : Finset (Site q.sides), E.card ≤ d →
    (∀ i ∈ E, block (w-1) 2 (v i)) → ∀ S : Finset (Site q.sides), S.card ≤ d →
      ‖accompanied q k u v E S ∅‖ ≤ surcharge q w E.card * (q.a^j)^S.card

lemma combine_patch (p : Fund k q) (d₀ : Affordable k q)
    (e : PatchEchoes k l c (w*(j+1+3)) m (j+1+1) q)
    (y : 0 < w) (a : 4*(w*2*d) ≤ lengthT q) : PatchOrders q k w j d m l c := by
  intro u v t g z E b h S s
  have b₀ : ((S ∪ E) \ S).card ≤ E.card := card_le_card (fun i h =>
    (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2)
  have z₀ := fun i (_ : i ∈ S) => z i
  have l₀ : 4*(w*(S ∪ E).card) ≤ lengthT q := by
    rw [Nat.mul_assoc w] at a
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((card_union_le _ _).trans (by omega)))) a
  have u₀ := patch_sites p d₀ e y g S (S ∪ E) (jointSite S E u v)
    (fun i _ => joint_patch z₀ h i) (patch_joint_signal z₀ h) l₀ subset_union_left
  simp only [joint_prod] at u₀
  rw [accompanied_value]
  exact u₀.trans (mul_le_mul_of_nonneg_right (charge_mono p.1 b₀)
    (pow_nonneg (pow_nonneg q.pos.le _) _))

end YMCS.Marked.Shell.LocalPhase
end
