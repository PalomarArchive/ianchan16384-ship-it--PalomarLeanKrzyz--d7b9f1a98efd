# A Proof of the Krzyż Conjecture in Lean

**Author:** Ian Chan

This repository contains a Lean 4 formalisation of the
Krzyż coefficient conjecture in all positive degrees.

For every holomorphic function $f$ on the open unit disc
satisfying $0 < |f(z)| \leq 1$, its Taylor coefficients satisfy

$$
|a_n| \leq \frac{2}{e}, \qquad n \geq 1.
$$

Equality holds precisely for functions of the form

$$
f(z) = \eta \exp\left(-\frac{1-\xi z^n}{1+\xi z^n}\right),
\qquad |\eta|=|\xi|=1.
$$

The formalisation establishes the coefficient bound,
characterisation of equality cases and sharpness for every
positive order, including attainment under the strict
modulus restriction.

## Repository structure

- `Challenge.lean` — formal theorem statements.
- `Solution.lean` — proofs of the advertised statements.
- `Krzyz/` — complete mathematical development.
- `formalization.yaml` — sources, attribution and AI disclosure.

## Verification

```bash
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

The proof development contains no sorry placeholders and
uses only `propext`, `Classical.choice` and `Quot.sound`.

[Palomar submission portal](https://submit.palomar-registry.org/)
