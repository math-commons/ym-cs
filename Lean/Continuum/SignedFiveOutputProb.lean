import SignedFiveOutputTV
/-! The normalized accepted outcome vector approaches the probability simplex. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

variable {C : Channel q.sides M}

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

variable {P₁ P₂ : Field M → ℂ}

variable {ι : Type} [Fintype ι] {Z₁ : ι → Comparison.Test N} {Z₂ : ι → Comparison.Test M}

def Probable (q : Mesh 1) (k : ℤ) (C : Channel q.sides M) (R : ℕ) (t : ℝ) :=
  ∀ (i : Site M) (ι : Type) [Fintype ι] (Z : ι → Comparison.Test M), Outcomes i R Z →
    (∑ z, ‖conditionalOut q k C (Z z)‖ ≤ 1+t) ∧
    ∃ p : ι → ℝ, (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 ∧
      ∑ z, ‖conditionalOut q k C (Z z) - (p z:ℂ)‖ ≤ Real.sqrt ((1+t)*(2*t)) + t

lemma ReadsClose.probable (a : ReadsClose q k C R 0) (l : Limited q k C R (t/2))
    (g : March o τ q d C) (u : q.a ≤ t/2) :
    Probable q k C R t := by
  intro i I _ Z e
  have y := l i I Z e
  have h := a.2 i I Z e
  rw [zero_add,pow_one] at h
  have v := sum_le_sum (s:=univ) (fun z _ => norm_le_norm_sub_add
    (conditionalOut q k C (Z z)) (unrestricted q k C (Z z)))
  simp_rw [sum_add_distrib,norm_sub_rev (conditionalOut _ _ _ _) (unrestricted _ _ _ _)] at v
  have b := v.trans ((add_le_add (h.trans u) y).trans_eq (by ring : t/2+(1+t/2) = 1+t))
  exact ⟨b,approximate _ (g.normal_out e (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) a.1))) b⟩

theorem output_probability (o : ℕ+) (p : 0 < τ) (h : L ∈ sizes) (b : Unlimited cap)
    (k : ℤ) (R : ℕ) (v : 0 < t) :
    ∀ᶠ q in approach thermalNode L, ∀ d ≤ actualDepth o τ (measuredCap o τ cap) q,
      ∀ M (C : Channel q.sides M), March o τ q d C → Probable q k C R t := by
  have g : Unlimited (spatialCap o cap) := b.restrict_cap (volume_often o)
  filter_upwards [output_tv o p h b k R 0,full_limited (τ:=τ) o h cap k (half_pos v),
    (g L h).eventually (eventually_ge_atTop R),(spacing L).eventually (gt_mem_nhds (half_pos v))]
    with q a f l y d w M C h₀
  exact (a d w M C h₀).probable (f d (w.trans (measured_fits _ _ _ _)) _ _ h₀ R l) h₀ y.le

end YMCS.Marked.Shell.LocalPhase
end
