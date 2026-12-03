import OMAStatements.S_mo_280566

-- Problem: Periodicity in Galois Cohomology
-- Upstream: formal-conjectures statements/mo-280566.lean:0 (declaration OMA.S_mo_280566.main)
-- Credit: @chikchikchak (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-- Squaring lifts a congruence to `1` modulo `2 ^ (m + 1)` to one modulo `2 ^ (m + 2)`. -/
theorem OMA.mo_280566_step (a m : ℕ) (ih : a ^ (2 ^ m) ≡ 1 [MOD 2 ^ (m + 1)]) :
    a ^ (2 ^ (m + 1)) ≡ 1 [MOD 2 ^ (m + 1 + 1)] := by
  rw [Nat.modEq_iff_dvd] at ih ⊢
  obtain ⟨k, hk⟩ := ih
  push_cast at hk ⊢
  refine ⟨k * (1 - 2 ^ m * k), ?_⟩
  rw [pow_succ 2 m, pow_mul]
  linear_combination (1 + (a : ℤ) ^ 2 ^ m - 2 ^ (m + 1) * k) * hk

theorem OMA.solution : type_of% @OMA.S_mo_280566.main := by
  intro a ν hν h
  have hodd : a % 2 = 1 := by
    have h2 : Nat.Coprime a 2 := Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (by omega)) h
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · have := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mod_eq_zero h0) h2
      norm_num at this
    · exact h1
  have key : ∀ m : ℕ, a ^ (2 ^ m) ≡ 1 [MOD 2 ^ (m + 1)] := by
    intro m
    induction m with
    | zero => simp [Nat.ModEq, hodd]
    | succ m ih => exact OMA.mo_280566_step a m ih
  have hν' : ν - 1 + 1 = ν := by omega
  simpa [hν'] using key (ν - 1)
