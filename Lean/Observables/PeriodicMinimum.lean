import PeriodicCriterion

/-!
# Fewer affine readings fail even at the interior reference law
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Periodic
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type*} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}

open Torus.ObservationGrid (cell)
variable {B : α → Cylinder.Base} {τ : α → Option ℝ}

variable {i : Fin m} {c : Fin m → ℂ}

variable {U : α → Partial i} {K : Estimator S i R}

open Matrix
variable {W₀ : Fin n → StateWord} {j : Fin n} {M : Matrix (Fin n) (Fin n) ℂ}

variable {T : RealTest S j W₀} {V₀ : α → Partial j}

lemma invisible (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (b : m+1 < n) :
    ∃ v, v ≠ 0 ∧ L v = 0 ∧ ∑ i, v i = 0 := by
  let total : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  let A := L.prod total
  have h : Module.finrank ℝ ((Fin m → ℝ) × ℝ) < Module.finrank ℝ (Fin n → ℝ) := by
    simpa only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,Module.finrank_self] using b
  obtain ⟨v,y,k⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=A) h)
  rw [LinearMap.mem_ker] at y
  refine ⟨v,k,congrArg Prod.fst y,?_⟩
  have w : total v = 0 := congrArg Prod.snd y
  simpa only [total,LinearMap.sum_apply,LinearMap.proj_apply] using w

lemma perturb (p : Probability q) (a : ∀ i, 0 < q i)
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (b : m+1 < n) :
    ∃ z, Probability z ∧ (∀ i, 0 < z i) ∧ z ≠ q ∧ L z = L q := by
  obtain ⟨v,e,y,w⟩ := invisible L b
  have c : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < q i + t * v i := by
    apply eventually_all.mpr
    intro i
    have f : Tendsto (fun t : ℝ => q i + t * v i) (𝓝[>] 0) (𝓝 (q i + 0 * v i)) :=
      tendsto_const_nhds.add ((tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds)
    rw [zero_mul,add_zero] at f
    exact f.eventually (lt_mem_nhds (a i))
  obtain ⟨t,u,k⟩ := (c.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  refine ⟨q + t • v,⟨fun i => (u i).le,?_⟩,u,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,p.2,w,mul_zero,add_zero]
  · intro d
    have : t • v = 0 := add_left_cancel (d.trans (add_zero q).symm)
    exact e ((smul_eq_zero.mp this).resolve_left k.ne')
  rw [map_add,map_smul,y,smul_zero,add_zero]

theorem fewer (h : Model l r n F ψ R₀) (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (b : m+1 < n) :
    ∃ q, Probability q ∧ (∀ i, 0 < q i) ∧ L q = L h.S.weight ∧
      mixture h.S q ≠ Choice.mean l := by
  obtain ⟨p,t⟩ := Choice.reference h.scalar h.theory h.rep h.S
  obtain ⟨q,y,w,u,v⟩ := perturb p h.S.weight_pos L b
  rw [t]
  exact ⟨q,y,w,v,fun g => u (Choice.mixture_injective h.scalar h.theory h.rep h.S g)⟩

#print axioms invisible
#print axioms perturb
#print axioms fewer

end YMCS.Marked.InfiniteBox.Periodic
