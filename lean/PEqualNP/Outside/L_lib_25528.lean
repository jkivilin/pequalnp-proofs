import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25528 :
  ∀ (n : ℕ) (D1 D : Fin n → Fin n → Bool) (p1 p ψ : Fin n → Fin n),
    (∀ u v : Fin n, p1 u = p1 v → p (ψ u) = p (ψ v)) →
    (∀ u v : Fin n, D1 u v = true → ∃ u' v' : Fin n, p u' = p (ψ u) ∧ p v' = p (ψ v) ∧ D u' v' = true) →
    ∀ c : Fin n → Fin 3, (∀ u v : Fin n, p u = p v → c u = c v) → (∀ u v : Fin n, D u v = true → c u ≠ c v) →
      (∀ u v : Fin n, p1 u = p1 v → c (ψ u) = c (ψ v)) ∧ (∀ u v : Fin n, D1 u v = true → c (ψ u) ≠ c (ψ v)) := by
  intro n D1 D p1 p ψ hψ1 hψ2 c hcp hcD
  refine ⟨fun u v huv => hcp _ _ (hψ1 u v huv), fun u v huv => ?_⟩
  obtain ⟨u', v', hu', hv', hD'⟩ := hψ2 u v huv
  rw [← hcp u' (ψ u) hu', ← hcp v' (ψ v) hv']
  exact hcD u' v' hD'
