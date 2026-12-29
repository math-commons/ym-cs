import CrossCompare

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board.EvenCube
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut

/-! The two-copy moments are even. On even sets, bound the coefficient
of each block in the moment-cumulant recursion, then use twin_compactness. -/

def moment (k : ℤ) (p : Label) (o : Mesh 1) (S : Finset Vertex) :=
  expectation (beta 1 o.a) k (fun U => expectation (beta 1 o.a) k (fun V =>
    ∏ v ∈ S, (baseY (site (pole o) v) p U - baseY (site (pole o) v) p V)))

theorem vacuum (k : ℤ) (p : Label) (o : Mesh 1) : moment k p o ∅ = 1 := by
  have e : expectation (beta 1 o.a) k (fun _ : Field o.sides => 1) = 1 := by
    simp only [expectation,mul_one]
    exact div_self (partition_ne (beta_pos o).le k _)
  simp only [moment,prod_empty,e]

theorem exchange (k : ℤ) (p : Label) (o : Mesh 1) (S : Finset Vertex) (h : Odd S.card) :
    moment k p o S = 0 := by
  let F := fun v => baseY (site (pole o) v) p
  have c (v) : Continuous (F v) := Y_continuous 1 _ _
  have e : moment k p o S = -moment k p o S := by
    unfold moment
    rw [twin_product _ _ c,← sum_neg_distrib]
    have l (T) (_ : T ∈ S.powerset) : S \ T ∈ S.powerset := mem_powerset.mpr sdiff_subset
    have u (T) (t : T ∈ S.powerset) : S \ (S \ T) = T := by
      apply Finset.ext
      intro i
      simp only [Finset.mem_sdiff]
      have : i ∈ T → i ∈ S := fun s => mem_powerset.mp t s
      tauto
    refine sum_bij' (fun T _ => S \ T) (fun T _ => S \ T) l l u u ?_
    intro T t
    rw [u T t,mul_comm (piece _ _ F (S \ T))]
    have b : (-1:ℂ)^(S \ T).card = -(-1:ℂ)^T.card := by
      have a := h.neg_one_pow (α := ℂ)
      rw [← card_sdiff_add_card_eq_card (mem_powerset.mp t),pow_add] at a
      have y := congrArg (fun z : ℂ => z * (-1)^T.card) a
      rw [mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one,neg_mul,one_mul] at y
      exact y
    rw [b,neg_mul,neg_neg]
  exact (mul_eq_zero.mp (show (2:ℂ)*moment k p o S = 0 by
    rw [two_mul,← sub_neg_eq_add,sub_eq_zero]
    exact e)).resolve_left (by norm_num)

/-- Expand at an anchor i. Only blocks containing i occur, so every
partition contributes once. The input bounds concern the blocks alone. -/
def Expansion (M K : Finset Vertex → ℂ) :=
  ∀ S : Finset Vertex, S.Nonempty → Even S.card → ∃ i ∈ S,
    M S = ∑ B ∈ S.powerset.filter (fun B => i ∈ B ∧ Even B.card), K B * M (S \ B)

def Controlled (M : Finset Vertex → ℂ) (r : ℝ) :=
  ∃ K, Expansion M K ∧ ∀ B, B.Nonempty → Even B.card → ‖K B‖ ≤ r^B.card

theorem assemble {M : Finset Vertex → ℂ} {r : ℝ}
    (e : M ∅ = 1) (c : Controlled M r) (u : 0 ≤ r)
    (S : Finset Vertex) (h : Even S.card) : ‖M S‖ ≤ (256*r)^S.card := by
  obtain ⟨K,g,f⟩ := c
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with a|b
    · simp [a,e]
    obtain ⟨i,_,w⟩ := g S b h
    let A := S.powerset.filter (fun B => i ∈ B ∧ Even B.card)
    have q : A.card ≤ 256 := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [card_powerset]
      have m := S.card_le_univ
      rw [vertex_count] at m
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) m).trans (by decide)
    rw [w]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _B ∈ A, (256:ℝ)^(S.card-1)*r^S.card := by
        apply sum_le_sum
        intro B t
        obtain ⟨a,d,v⟩ := mem_filter.mp t
        have l := mem_powerset.mp a
        have m : S \ B ⊂ S := ⟨sdiff_subset,fun j => (mem_sdiff.mp (j (l d))).2 d⟩
        have z := card_sdiff_add_card_eq_card l
        have y : Even (S \ B).card := by
          rw [card_sdiff_of_subset l]
          obtain ⟨m,w₁⟩ := h
          obtain ⟨n,w₂⟩ := v
          exact ⟨m-n,by omega⟩
        have x := card_lt_card m
        rw [norm_mul]
        refine (mul_le_mul (f B ⟨i,d⟩ v) (ih _ m y) (norm_nonneg _) (by positivity)).trans ?_
        rw [mul_pow,mul_left_comm,← pow_add,add_comm B.card,z]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ ≤ 256 * ((256:ℝ)^(S.card-1)*r^S.card) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast q) (by positivity)
      _ = _ := by
        have z := card_pos.mpr b
        rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel z,mul_pow]

theorem cube {k : ℤ} {p : Label} {o : Mesh 1} {a C : ℝ}
    (c : 0 ≤ C) (b : Controlled (moment k p o) (C*a^4)) :
    ‖twinRead k p o (pole o)‖ ≤ (256*C)^8*a^32 := by
  have h := assemble (vacuum k p o) b (by positivity) univ
    (by rw [card_univ,vertex_count]; exact ⟨4,rfl⟩)
  rw [card_univ,vertex_count,← mul_assoc,mul_pow _ (a^4),← pow_mul] at h
  exact h

def EvenControl (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in schedule δ,
    let o := smallCube (1/(q:ℝ)) a
    Controlled (moment k (Cyclic.diag 0) o) (C*a^4) ∧ Controlled (moment k mixed01 o) (C*a^4)

theorem compact {k : ℤ} {δ : ℝ} (p : 0 < δ) (e : EvenControl k.natAbs δ) :
    PhysicalCompact k := by
  apply (twin_compactness k p).mpr
  refine e.mono fun q l => ?_
  obtain ⟨C,c,b⟩ := l
  refine ⟨2*(256*C)^8,?_⟩
  filter_upwards [b] with a y
  let o := smallCube (1/(q:ℝ)) a
  apply (twin_le_iff _ o (pole_interior _ _) _).mpr
  rw [twinTotal,Complex.add_re,mul_assoc,two_mul]
  exact add_le_add ((Complex.re_le_norm _).trans (cube c y.1))
    ((Complex.re_le_norm _).trans (cube c y.2))

#print axioms vacuum
#print axioms exchange
#print axioms assemble
#print axioms cube
#print axioms compact

end YMCS.Marked.XJ.Match.Cross.Gram.Board.EvenCube
