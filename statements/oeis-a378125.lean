import Mathlib

/-!
# A378125: Triangle T(n, k) read by rows. Let m be a nonzero rational number then T(n, m mod (n+1)) is the n-th coefficient in the Hasse-Weil

Source: https://oeis.org/A378125
Credit: @chikchikchak

The entry (offset 0) reads: let `m` be a nonzero rational number; then `T(n, m mod (n+1))` is the
`n`-th coefficient of the Hasse-Weil L-series (the coefficient of `q^(n+1)` in the q-expansion)
of the elliptic curve `E_m : -4*x^3 + ((m+1)^2 + 8)*x^2 - 2*(m+3)*x + 1 - y^2 = 0`.
Its first comment restricts this to `m = b/c` with `c` coprime to `n+1`: otherwise `m mod (n+1)`
is undefined. The table itself is computed by the entry's PARI program, which takes the
representative `m = k + n + 1` of the class `k`:
`T(n, k) = ellak(ellinit(ellfromeqn(-4*x^3 + ((k+n+2)^2 + 8)*x^2 - 2*(k+n+4)*x + 1 - y^2)), n+1)`.

`main` states the claim of the name: for every nonzero rational `m` whose denominator is coprime
to `n+1`, the `(n+1)`-th Dirichlet coefficient of `L(E_m, s)` equals `T(n, m mod (n+1))`.

Model: the substitution `X = -4*x`, `Y = -4*y` (what `ellfromeqn` does) turns the equation of
`E_m` into `Y^2 = X^3 + ((m+1)^2 + 8)*X^2 + 8*(m+3)*X + 16`, an isomorphic curve over `ℚ`. Its
discriminant is `4096*m^2*(m^3 + 4*m^2 + 23*m + 9)`, nonzero for every rational `m ≠ 0`, and its
j-invariant is the one given in the entry's comments. The coefficients are Mathlib's
`WeierstrassCurve.LFunction`, the Hasse-Weil L-function as a Dirichlet series, whose local factors
come from a minimal model at every prime, so they do not depend on the chosen model.
-/

namespace OMA.S_oeis_a378125

/-- The curve `E_m` in Weierstrass form `Y^2 = X^3 + ((m+1)^2 + 8)*X^2 + 8*(m+3)*X + 16`. -/
def curve (m : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, (m + 1) ^ 2 + 8, 0, 8 * (m + 3), 16⟩

/-- `T(n, k)`, as in the entry's PARI program: the `(n+1)`-th coefficient of `L(E_{k+n+1}, s)`. -/
noncomputable def T (n k : ℕ) : ℤ :=
  (curve ((k + n + 1 : ℕ) : ℚ)).LFunction (n + 1)

/-- `m mod N` for a rational `m = b/c` with `c` coprime to `N`: the residue in `[0, N)` of
`b * c⁻¹` modulo `N`. -/
def ratMod (m : ℚ) (N : ℕ) : ℕ :=
  ((m.num : ZMod N) * (m.den : ZMod N)⁻¹).val

theorem main :
    ∀ n : ℕ, ∀ m : ℚ, m ≠ 0 → Nat.Coprime m.den (n + 1) →
      (curve m).LFunction (n + 1) = T n (ratMod m (n + 1)) := by
  sorry

end OMA.S_oeis_a378125
