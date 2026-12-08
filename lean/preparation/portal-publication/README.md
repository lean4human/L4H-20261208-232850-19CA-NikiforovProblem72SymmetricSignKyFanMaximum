# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nikiforov’s Problem 7.2 on the maximum Ky Fan k-norm of symmetric sign matrices

## Original statement

    For every pair of integers $n\ge k\ge 2$, determine the exact maximum of
    $$\|A\|_{*k}=\sum_{i=1}^{k}\sigma_i(A)$$
    over real symmetric $n\times n$ matrices with every entry in $\{-1,1\}$. Here the singular values are in nonincreasing order and counted with multiplicity.
    
    The Lean target uses the following algebraic candidate $C(n,k)$. Give each upper-triangular entry, including the diagonal, of an $(n-1)\times(n-1)$ symmetric block an independent sign. For each assignment $b$, form $B_b$ by adjoining a first row and column of ones, and list the real roots $\lambda_{b,1},\ldots,\lambda_{b,n}$ of its characteristic polynomial, with multiplicity. Form the polynomial
    $$
    P_{n,k}(t)=
    \prod_b\ \prod_{\substack{I\subseteq\{1,\ldots,n\}\\ |I|=k}}\ 
    \prod_{\varepsilon\in\{-1,1\}^{I}}
    \left(t-\sum_{i\in I}\varepsilon_i\lambda_{b,i}\right).
    $$
    Let $C(n,k)$ be its largest real root. Prove that $\|A\|_{*k}\le C(n,k)$ for every admissible $A$ and that some admissible matrix of order $n$ attains $C(n,k)$.

## Source or original work

    Vladimir Nikiforov, Extrema of graph eigenvalues, arXiv:1502.00359v1 (2 February 2015), §7, Problem 7.2, p. 29.

## Definitions and assumptions

    The order $n$ and the norm index $k$ are quantified independently subject to $n\ge k\ge 2$. Symmetry means $A^{\mathsf T}=A$. Both signs are allowed on the diagonal. The root positions in $I$ are distinct even when two roots have the same value.
