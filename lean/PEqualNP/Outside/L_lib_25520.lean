import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25520_aux

abbrev F := ZMod 2

lemma two_cases (e : F) : e = 0 ∨ e = 1 := by revert e; decide

lemma count (R D : ℕ) (h : R ≤ D) : ((Finset.Icc 1 D).filter (fun t => t ≤ R)).card = R := by
  have : (Finset.Icc 1 D).filter (fun t => t ≤ R) = Finset.Icc 1 R := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [this, Nat.card_Icc]; omega

variable {r d : ℕ} (a : Fin r → Fin d → F) (b : Fin r → F)

/-- a solution makes every vector of the second span satisfy v · y = e -/
lemma sol_ker (S : Set (Fin r)) (y : Fin d → F) (hy : ∀ j ∈ S, ∑ i, a j i * y i = b j) :
    Submodule.span F ((fun j => (a j, b j)) '' S) ≤
      LinearMap.ker ((∑ i : Fin d, (y i) • (LinearMap.proj i).comp (LinearMap.fst F (Fin d → F) F)) -
        LinearMap.snd F (Fin d → F) F) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
    LinearMap.proj_apply, LinearMap.snd_apply, smul_eq_mul]
  rw [← hy j hj]
  simp [mul_comm]

lemma rouche (S : Set (Fin r)) :
    (¬ ∃ y : Fin d → F, ∀ j ∈ S, ∑ i, a j i * y i = b j) ↔
      ((0 : Fin d → F), (1 : F)) ∈ Submodule.span F ((fun j => (a j, b j)) '' S) := by
  constructor
  · intro hno
    by_contra hmem
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
    have h1 : φ (0, 1) = 1 := by rcases two_cases (φ (0, 1)) with h | h; exact absurd h hφ; exact h
    apply hno
    let ψ : (Fin d → F) →ₗ[F] F := φ.comp (LinearMap.inl F (Fin d → F) F)
    refine ⟨fun i => ψ (fun k => if i = k then 1 else 0), fun j hj => ?_⟩
    have hz : φ (a j, b j) = 0 := by
      have : φ (a j, b j) ∈ (Submodule.span F ((fun j => (a j, b j)) '' S)).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, hj, rfl⟩)
      rw [hmap] at this; exact (Submodule.mem_bot F).1 this
    have split : φ (a j, b j) = ψ (a j) + b j * φ (0, 1) := by
      have e1 : (a j, b j) = (a j, (0 : F)) + b j • ((0 : Fin d → F), (1 : F)) := by
        ext <;> simp
      rw [e1, map_add, map_smul, smul_eq_mul]
      rfl
    have hψ := LinearMap.pi_apply_eq_sum_univ ψ (a j)
    rw [split, h1, mul_one, hψ] at hz
    simp only [smul_eq_mul] at hz
    have : ∑ i, a j i * ψ (fun k => if i = k then 1 else 0) = -b j := eq_neg_of_add_eq_zero_left hz
    rw [this]
    rcases two_cases (b j) with h | h <;> rw [h] <;> decide
  · rintro hmem ⟨y, hy⟩
    have := sol_ker a b S y hy hmem
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply, LinearMap.snd_apply,
      Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_sub, neg_eq_zero, one_ne_zero] at this

lemma rank_facts (S : Set (Fin r)) :
    Module.finrank F (Submodule.span F (a '' S)) ≤ Module.finrank F (Submodule.span F ((fun j => (a j, b j)) '' S)) ∧
    Module.finrank F (Submodule.span F ((fun j => (a j, b j)) '' S)) ≤ Module.finrank F (Submodule.span F (a '' S)) + 1 ∧
    (Module.finrank F (Submodule.span F ((fun j => (a j, b j)) '' S)) = Module.finrank F (Submodule.span F (a '' S)) + 1 ↔
      ((0 : Fin d → F), (1 : F)) ∈ Submodule.span F ((fun j => (a j, b j)) '' S)) := by
  set V1 := Submodule.span F ((fun j => (a j, b j)) '' S)
  set V0 := Submodule.span F (a '' S)
  let f : V1 →ₗ[F] (Fin d → F) := (LinearMap.fst F (Fin d → F) F).comp V1.subtype
  have hrange : LinearMap.range f = V0 := by
    simp only [f, LinearMap.range_comp, Submodule.range_subtype, V1, Submodule.map_span, V0]
    congr 1
    ext v; simp
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange] at hrn
  have hk1 : Module.finrank F (LinearMap.ker f) ≤ 1 := by
    let g : LinearMap.ker f →ₗ[F] F := (LinearMap.snd F (Fin d → F) F).comp (V1.subtype.comp (LinearMap.ker f).subtype)
    have hg : Function.Injective g := by
      rintro ⟨⟨⟨v, e⟩, hv⟩, hk⟩ ⟨⟨⟨v', e'⟩, hv'⟩, hk'⟩ h
      rw [LinearMap.mem_ker] at hk hk'
      simp only [g, f, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply,
        LinearMap.fst_apply] at h hk hk'
      subst hk; subst hk'; subst h; rfl
    have := LinearMap.finrank_le_finrank_of_injective hg
    rwa [Module.finrank_self] at this
  have hkiff : Module.finrank F (LinearMap.ker f) = 1 ↔ ((0 : Fin d → F), (1 : F)) ∈ V1 := by
    constructor
    · intro h1
      have hne : LinearMap.ker f ≠ ⊥ := by
        intro hb; rw [hb, finrank_bot] at h1; exact absurd h1 (by norm_num)
      obtain ⟨⟨⟨v, e⟩, hv⟩, hk, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      rw [LinearMap.mem_ker] at hk
      simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearMap.fst_apply] at hk
      have he : e ≠ 0 := by
        intro he; apply hne0; ext <;> simp [hk, he]
      have he1 : e = 1 := by rcases two_cases e with h | h; exact absurd h he; exact h
      simp only [hk, he1] at hv
      exact hv
    · intro hm
      have hne : LinearMap.ker f ≠ ⊥ := by
        intro hb
        have : (⟨((0 : Fin d → F), (1 : F)), hm⟩ : V1) ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker]; rfl
        rw [hb, Submodule.mem_bot] at this
        have := congrArg (fun z : V1 => (z : (Fin d → F) × F).2) this
        simp at this
      have h0 : Module.finrank F (LinearMap.ker f) ≠ 0 := by
        rw [Ne, Submodule.finrank_eq_zero]; exact hne
      omega
  refine ⟨by omega, by omega, ?_⟩
  rw [← hkiff]
  omega

end PEqualNP.Outside.L_lib_25520_aux

open PEqualNP.Outside.L_lib_25520_aux in
theorem PEqualNP.Outside.L_lib_25520 :
  ∀ (r d : ℕ) (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2),
    let R0 : (Fin r → Bool) → ℕ := fun x =>
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image a {j | x j = true}))
    let R1 : (Fin r → Bool) → ℕ := fun x =>
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true}))
    (∀ x z : Fin r → Bool, (∀ j, x j = true → z j = true) → R0 x ≤ R0 z ∧ R1 x ≤ R1 z) ∧
    ∀ x : Fin r → Bool,
      R0 x ≤ R1 x ∧ R1 x ≤ R0 x + 1 ∧
      ((¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) ↔
        R1 x = R0 x + 1) ∧
      ((¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) ↔
        Odd (((Finset.Icc 1 (d + 1)).filter (fun t => t ≤ R1 x)).card +
          ((Finset.Icc 1 d).filter (fun t => t ≤ R0 x)).card)) := by
  intro r d a b R0 R1
  refine ⟨?_, ?_⟩
  · intro x z hxz
    have hsub : {j | x j = true} ⊆ {j | z j = true} := fun j hj => hxz j hj
    exact ⟨Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hsub)),
      Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hsub))⟩
  · intro x
    obtain ⟨h1, h2, h3⟩ := rank_facts a b {j | x j = true}
    have hro := rouche a b {j | x j = true}
    have hS : (¬ ∃ y : Fin d → F, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) ↔
        (¬ ∃ y : Fin d → F, ∀ j ∈ {j | x j = true}, ∑ i, a j i * y i = b j) := Iff.rfl
    have hd0 : R0 x ≤ d := by
      have := Submodule.finrank_le (Submodule.span F (a '' {j | x j = true}))
      rwa [Module.finrank_fin_fun] at this
    have hd1 : R1 x ≤ d + 1 := by
      have := Submodule.finrank_le (Submodule.span F ((fun j => (a j, b j)) '' {j | x j = true}))
      rwa [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at this
    have e0 : R0 x = Module.finrank F (Submodule.span F (a '' {j | x j = true})) := rfl
    have e1 : R1 x = Module.finrank F (Submodule.span F ((fun j => (a j, b j)) '' {j | x j = true})) := rfl
    refine ⟨by rw [e0, e1]; exact h1, by rw [e0, e1]; exact h2, ?_, ?_⟩
    · rw [hS, hro, e0, e1, h3]
    · have h1' : R0 x ≤ R1 x := h1
      have h2' : R1 x ≤ R0 x + 1 := h2
      rw [hS, hro, ← h3, ← e0, ← e1, count _ _ hd1, count _ _ hd0, Nat.odd_iff]
      omega
