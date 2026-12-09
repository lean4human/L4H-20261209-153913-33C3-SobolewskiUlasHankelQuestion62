# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Multiple roots of weighted binary digit-sum Hankel determinants (Sobolewski–Ulas Question 6.2)

## Original statement

    Do there exist an integer $n\ge 2$ and a complex number $z$ such that $z$ is a multiple root of $H(n,t)$, with $z\ne 0$ and $z/2$ not a root of unity?

## Source or original work

    Bartosz Sobolewski and Maciej Ulas, Hankel determinants of weighted binary sums of digits, arXiv:2607.09376v1 (10 July 2026). §6, p. 35, Question 6.2. The definitions are in §1.1, p. 3.

## Definitions and assumptions

    For a nonnegative integer $u=\sum_{j\ge 0}\varepsilon_j2^j$, let $\varepsilon_j\in\{0,1\}$ be its binary digits, starting at the least significant position. Put
    $$
    S(u,t)=\sum_{j\ge 0}\varepsilon_jt^j,\qquad
    H(n,t)=\det\bigl[S(i+j,t)\bigr]_{0\le i,j<n}.
    $$
    The sums are finite and the determinant is a polynomial in $t$ over $\mathbb C$. A complex number $\zeta$ is a root of unity if $\zeta^d=1$ for some positive integer $d$. A multiple root $z$ satisfies $H(n,z)=0$ and $\left.\frac{\mathrm d}{\mathrm dt}H(n,t)\right|_{t=z}=0$.
