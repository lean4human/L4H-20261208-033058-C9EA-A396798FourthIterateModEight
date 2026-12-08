# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    OEIS A396798 Fourth Compositional Iterate Modulo 8

## Original statement

    Prove that for every integer $n>2$, the coefficient of $X^n$ in the fourth compositional iterate $A^{\circ 4}$ is divisible by $8$.

## Source or original work

    Paul D. Hanna, OEIS A396798 (2026). OEIS A396798, fourth %C conjecture on A^4(x). The %F introduction and formula (1.a) define the series and its iterates. Dev D. Goyal’s subsequent written proof appears in Corollary 3.2 of his October 2026 preprint.

## Definitions and assumptions

    Let $A\in\mathbb{Z}[[X]]$ be the zero-constant-term series satisfying
    $$A=X+A^{\circ 4}\cdot A^{\circ 5}.$$
    Define $A^{\circ 0}=X$ and $A^{\circ(k+1)}=A^{\circ k}\circ A$ for every $k\ge 0$. The dot denotes ordinary multiplication of formal power series.
