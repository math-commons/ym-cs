import SignedFiveOnlyCore
import CloverShellInteriorSection
/-! Test a fine plaquette or a coarse prediction at the same fine anchor. -/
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

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

def eitherProbe (f g : Probe) : Probe where
  f U := 1-(1-f.f U)*(1-g.f U)
  meas := measurable_const.sub ((measurable_const.sub f.meas).mul (measurable_const.sub g.meas))
  pos U := sub_nonneg.mpr (mul_le_one₀ (sub_le_self _ (f.pos U)) (sub_nonneg.mpr (g.hi U))
    (sub_le_self _ (g.pos U)))
  hi U := sub_le_self _ (mul_nonneg (sub_nonneg.mpr (f.hi U)) (sub_nonneg.mpr (g.hi U)))

lemma PatchSignal.either {g : Probe} (v : PatchSignal w m t f) (a : PatchSignal w m t g) :
    PatchSignal w m t (eitherProbe f g) := by
  constructor
  · intro U V e
    simp only [eitherProbe,v.local_time _ _ e,a.local_time _ _ e]
  intro N U e
  by_cases b : f.f (input U) = 0
  · exact a.fire _ _ (fun c => e (by simp [eitherProbe,b,c]))
  exact v.fire _ _ b

lemma fine_patch (g : 0 < m) (e : 2 ≤ w) (b : ρ ≤ t) :
    PatchSignal w m ρ (anyFace t) := by
  refine ⟨(signal_grow e t).local_time,fun N U a => ?_⟩
  have v := mt (face_seen U t).mpr a
  push Not at v
  obtain ⟨d,h⟩ := v
  refine Set.mem_iUnion.mpr ⟨(fun _ => (⟨0,g⟩:Fin m)),Set.mem_iUnion.mpr ⟨d,?_⟩⟩
  have z : atSlot N (fun _ => (⟨0,g⟩:Fin m)) = 0 := by funext i; simp [atSlot]
  rw [z]
  exact b.trans_lt h

lemma fraction_small (o : ℕ+) : portion o ≤ 1 := by
  have e : 1 ≤ enlargement o := by
    unfold enlargement
    linarith [sq_nonneg (4*o.val:ℝ),sq_nonneg (14*o.val:ℝ)]
  exact (div_le_one (pow_pos (zero_lt_one.trans_le e) _)).mpr (one_le_pow₀ e)

end YMCS.Marked.Shell.LocalPhase
end
