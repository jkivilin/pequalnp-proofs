import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25533 :
  ∀ (n : ℕ) (D : Fin n → Fin n → Bool) (p : Fin n → Fin n) (a b x y : Fin n),
    (∀ u v : Fin n, D u v = D v u) → D a b = false →
    D a x = true → D b x = true → D a y = true → D b y = true → D x y = true →
    let D' : Fin n → Fin n → Bool := fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D u v
    ∃ f : Fin 4 → Fin n, ∀ i j : Fin 4, i ≠ j → ∃ u v : Fin n, p u = f i ∧ p v = f j ∧ D' u v = true := by
  intro n D p a b x y hs hab hax hbx hay hby hxy D'
  have hD' : ∀ u v, D u v = true → D' u v = true := fun u v h => by
    simp only [D']; split_ifs <;> simp [h]
  have e1 : D' a b = true := by simp [D']
  have e2 : D' b a = true := by simp [D']
  have e3 := hD' a x hax
  have e4 := hD' x a (by rw [hs]; exact hax)
  have e5 := hD' b x hbx
  have e6 := hD' x b (by rw [hs]; exact hbx)
  have e7 := hD' a y hay
  have e8 := hD' y a (by rw [hs]; exact hay)
  have e9 := hD' b y hby
  have e10 := hD' y b (by rw [hs]; exact hby)
  have e11 := hD' x y hxy
  have e12 := hD' y x (by rw [hs]; exact hxy)
  refine ⟨![p a, p b, p x, p y], fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact ⟨_, _, rfl, rfl, e1⟩ | exact ⟨_, _, rfl, rfl, e2⟩ | exact ⟨_, _, rfl, rfl, e3⟩
    | exact ⟨_, _, rfl, rfl, e4⟩ | exact ⟨_, _, rfl, rfl, e5⟩ | exact ⟨_, _, rfl, rfl, e6⟩
    | exact ⟨_, _, rfl, rfl, e7⟩ | exact ⟨_, _, rfl, rfl, e8⟩ | exact ⟨_, _, rfl, rfl, e9⟩
    | exact ⟨_, _, rfl, rfl, e10⟩ | exact ⟨_, _, rfl, rfl, e11⟩ | exact ⟨_, _, rfl, rfl, e12⟩
