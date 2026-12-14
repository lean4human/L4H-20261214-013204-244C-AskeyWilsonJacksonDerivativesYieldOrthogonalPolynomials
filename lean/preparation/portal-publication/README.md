# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Orthogonal polynomials from Jackson derivatives of the Askey–Wilson generating function

## Original statement

    For each admissible choice of real parameters $a,b,c,d,q,t$, does there exist a family of real polynomials $\{P_n\}_{n\ge -1}$, depending on these parameters, that satisfies the following identity for every order $n\ge 0$ and every $x\in[-1,1]$ where the series converges at the arguments needed through order $n$?
    
    $$
    (D_{q,t}^{\,n}F)(x,t)=P_n(x)F(x,t).
    $$
    
    Both occurrences of the generating function use the same Askey–Wilson series.
    
    $$
    F(x,s)=\sum_{i=0}^{\infty}\frac{s^i}{(q;q)_i}\,AW_i(x\mid a,b,c,d,q).
    $$
    
    The polynomials must satisfy a three-term recurrence with real coefficients $\alpha_n,\beta_n,\gamma_n$ independent of $x$.
    
    $$
    P_{n+1}(x)=(\alpha_n x+\beta_n)P_n(x)-\gamma_nP_{n-1}(x)\qquad(n\ge 0).
    $$
    
    Require $\alpha_n\ne 0$ for $n\ge 0$ and $\gamma_n\ne 0$ for $n\ge 1$. The initial member $P_{-1}$ is part of the family.

## Source or original work

    Paweł J. Szabłowski, On Peculiar Properties of Generating Functions of Some Orthogonal Polynomials, second arXiv version, 2012, Section Three, Problem One, page eight.

## Definitions and assumptions

    Work over the reals with $-1<q<1$ and $|t|<1$. Assume $(abcdq^{n+i-1};q)_{n-i}\ne 0$ for all integers $0\le i\le n$. For the identity of order $n$, require the series defining $F(x,q^jt)$ to converge for every integer $0\le j\le n$. The paper treats $q=1$ through a separately rescaled classical limit.
    
    Use the following finite products, with empty products equal to one.
    
    $$
    (z;q)_m=\prod_{j=0}^{m-1}(1-zq^j),\qquad
    (z_1,\ldots,z_k;q)_m=\prod_{\ell=1}^{k}(z_\ell;q)_m.
    $$
    
    $$
    [k]_q=\sum_{j=0}^{k-1}q^j,\qquad
    [k]_q!=\prod_{\ell=1}^{k}[\ell]_q,\qquad
    {n\brack i}_q=\frac{[n]_q!}{[n-i]_q!\,[i]_q!}\quad(0\le i\le n).
    $$
    
    Use the continuous dual Hahn polynomials of Equation $(1.5)$ with real parameters $u,v,w$, for $n\ge 0$.
    
    $$
    \begin{aligned}
    \psi_{-1}(x\mid u,v,w,q)&=0,\qquad \psi_0(x\mid u,v,w,q)=1,\\
    \psi_{n+1}(x\mid u,v,w,q)&=(2x-d_n)\psi_n(x\mid u,v,w,q)
     - f_{n-1}(1-q^n)\psi_{n-1}(x\mid u,v,w,q),\\
    d_n&=(u+v+w)q^n+uvwq^{n-1}(1-q^n-q^{n+1}),\\
    f_n&=(1-uvq^n)(1-uwq^n)(1-vwq^n).
    \end{aligned}
    $$
    
    At $n=0$ the backward term is zero. The coefficient $d_0$ simplifies to $u+v+w-uvw$, also its removable-limit value at $q=0$. Set $AW_{-1}=0$ and use Equation $(1.6)$ for $n\ge 0$.
    
    $$
    AW_n(x\mid a,b,c,d,q)=
    \sum_{i=0}^n {n\brack i}_q(-a)^{n-i}q^{\binom{n-i}{2}}
    \frac{(bcq^i,bdq^i,cdq^i;q)_{n-i}}{(abcdq^{n+i-1};q)_{n-i}}\,
    \psi_i(x\mid b,c,d,q).
    $$
    
    Use the Jackson operator of Remark Three for $s\ne 0$.
    
    $$
    D_{q,s}g(s)=\frac{g(qs)-g(s)}{s(q-1)}.
    $$
    
    Its zeroth iterate is the identity. At $s=0$ the power-series rule in Equation $(3.1)$ gives $(D_{q,s}^{\,n}F)(x,0)=AW_n(x\mid a,b,c,d,q)/(1-q)^n$.
