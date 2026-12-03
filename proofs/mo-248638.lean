import OMAStatements.S_mo_248638

-- Problem: MathOverflow 248638 (pullback squares of sets and bijective fiber maps)
-- Upstream: formal-conjectures statements/mo-248638.lean:0 (declaration OMA.S_mo_248638.main)
-- Credit: @chikchikchak (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_248638.main := by
  intro M N T U f p q d comm
  constructor
  · intro H m
    constructor
    · rintro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ he
      have he' : d t₁ = d t₂ := congrArg Subtype.val he
      have hq : q (d t₁) = f m := by rw [comm, h₁]
      obtain ⟨t, -, ht⟩ := H m (d t₁) hq
      have e1 := ht t₁ ⟨h₁, rfl⟩
      have e2 := ht t₂ ⟨h₂, he'.symm⟩
      exact Subtype.ext (e1.trans e2.symm)
    · rintro ⟨u, hu⟩
      obtain ⟨t, ⟨ht1, ht2⟩, -⟩ := H m u hu
      exact ⟨⟨t, ht1⟩, Subtype.ext ht2⟩
  · intro H m u hu
    obtain ⟨⟨t, ht⟩, he⟩ := (H m).2 ⟨u, hu⟩
    have hdt : d t = u := congrArg Subtype.val he
    refine ⟨t, ⟨ht, hdt⟩, ?_⟩
    rintro t' ⟨ht', hdt'⟩
    have key := (H m).1 (a₁ := ⟨t', ht'⟩) (a₂ := ⟨t, ht⟩) (Subtype.ext (by
      show d t' = d t
      rw [hdt', hdt]))
    exact congrArg Subtype.val key
