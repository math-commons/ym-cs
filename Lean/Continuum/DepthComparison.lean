import DepthStatement

/-! The comparison statements on actual selections. The signed cap below
is on a fixed output shape, with a lower cutoff independent of that shape. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.ObservationGrid
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Torus.Vacuum.Forest.Repeated

theorem signed_actual {l : ℕ+} {τ γ D E : ℝ} {k : ℤ} {p : Setup l τ k} {H : ℕ}
    (ht : 0 < τ) (x : Tracing p γ D E H) : SignedTest p γ D E H := by
  obtain ⟨_,_,u,v,w,f⟩ := x.of_add ht (x.tested_jets ht).added
  exact x.signed f u v w

theorem signed_depth_cap {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (E : ℝ) (H : ℕ),
        Tracing r.setup r.γ r.D E H ∧ SignedTest r.setup r.γ r.D E H ∧
        ∃ B₀ : ℝ, ∀ B : ℝ, ∀ M : Shape, ∀ ε : ℝ, 0 < ε → ∃ d : ℕ,
          ∀ F, B₀ ≤ F → F ≤ B → ∀ n n' : ℕ, d ≤ n → d ≤ n' →
            ∃ J J' : Comparison.Laws M, ReadAt r.setup r.γ r.D M F n J ∧
              ReadAt r.setup r.γ r.D M F n' J' ∧
              ∀ u, ‖perLog r.setup J' u - perLog r.setup J u‖ ≤ ε := by
  obtain ⟨L₁,h⟩ := uniform_trial_input ht
  obtain ⟨L₂,g⟩ := classical_jets ht
  refine ⟨max L₁ L₂,?_⟩
  intro l o hl e k
  obtain ⟨i,j⟩ := max_lt_iff.mp e
  obtain ⟨⟨_,x⟩,sm⟩ := h l o hl i
  have a := (g l o (by omega) j).2
  obtain ⟨r,_,_,E,H,_,_,tr,_⟩ := traced_selection
    (trial_coupled_iteration (by omega) ht x sm (fun n => (a n).1) k) hl ht
      (canonical_profiles k) a
  have v := signed_actual ht tr
  exact ⟨r,E,H,tr,v,tr.cap v⟩

theorem depth_comparison {τ : ℝ} (ht : 0 < τ) (k : ℤ) :
    ∃ (l m : ℕ+) (r : Recipe l τ k) (s : Recipe m τ k)
      (P Q : ℝ → Shape) (R V W b d : ℝ),
      Odd l.val ∧ Odd m.val ∧ 32 ≤ l.val ∧ 32 ≤ m.val ∧ Nat.Coprime l.val m.val ∧
      Measurement r P R V b ∧ Measurement s Q R W d ∧
      Sparse r P s Q R ∧ Paper r P s Q R := by
  obtain ⟨l,m,r,s,P,Q,R,V,W,b,d,o,j,hl,hm,c,i,n,f,g⟩ := depth_criterion ht k
  exact ⟨l,m,r,s,P,Q,R,V,W,b,d,o,j,hl,hm,c,i,n,
    f.mp (partition_limit k),g.mp (partition_limit k)⟩

end YMCS.Descent
