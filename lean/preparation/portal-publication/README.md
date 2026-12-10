# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Spectra and energies of subgroup generating bipartite graphs of finite cyclic groups

## Original statement

    Does every finite cyclic group $G$, including the group of order one, have a subgroup generating bipartite graph $B(G)$ satisfying all of the following properties? Write $N=|V(B(G))|$ and let $K_N$ be the complete graph on $N$ vertices.
    
    1. The adjacency spectrum is nonintegral. The Laplacian, signless Laplacian, and common-neighborhood spectra are integral.
    2. $E(B(G))<N$.
    3. Each energy is at most the corresponding complete-graph energy.
       $$
       \begin{aligned}
       E(B(G)) &\le E(K_N), & LE(B(G)) &\le LE(K_N),\\
       LE^+(B(G)) &\le LE^+(K_N), & E_{\mathrm{CN}}(B(G)) &\le E_{\mathrm{CN}}(K_N).
       \end{aligned}
       $$
    4. $E(B(G))\le LE(B(G))$.

## Source or original work

    Shrabani Das, Ahmad Erfanian and Rajat Kanti Nath, Certain topological indices and spectral properties of SGB-graphs of finite cyclic groups, arXiv:2602.07587v1, 7 February 2026. DOI 10.48550/arXiv.2602.07587. Closing paragraph of Section 5, items (a)–(c) and “It may be interesting to conclude the same for any cyclic group.” Printed and PDF p. 18. Graph definition on p. 1 and spectral conventions on pp. 7–8.

## Definitions and assumptions

    Write $\mathcal L(G)$ for the set of all subgroups of $G$. The vertex set of $B(G)$ is the disjoint union $(G\times G)\sqcup\mathcal L(G)$. The pair $(a,b)$ is adjacent to $H$ exactly when $H=\langle a,b\rangle$. All ordered pairs, including pairs with $a=b$, and all subgroup vertices, including the trivial subgroup, are present. Every edge joins the two parts.
    
    For a graph $X$ with at least one vertex, let $A$ be its adjacency matrix and $D$ its diagonal degree matrix. Set $L=D-A$ and $Q=D+A$. The common-neighborhood matrix $\mathrm{CN}$ has zero diagonal, and its entry for two distinct vertices is their number of common neighbors. For a real symmetric matrix $M$, write $\operatorname{Spec}(M)$ for its eigenvalue multiset with algebraic multiplicities. An integral spectrum consists of integers.
    
    Write $d=2|E(X)|/|V(X)|$ for the mean degree of the whole graph. The four energies are
    
    $$
    \begin{aligned}
    E(X) &= \sum_{\lambda\in\operatorname{Spec}(A)}|\lambda|, &
    E_{\mathrm{CN}}(X) &= \sum_{\lambda\in\operatorname{Spec}(\mathrm{CN})}|\lambda|,\\
    LE(X) &= \sum_{\lambda\in\operatorname{Spec}(L)}|\lambda-d|, &
    LE^+(X) &= \sum_{\lambda\in\operatorname{Spec}(Q)}|\lambda-d|.
    \end{aligned}
    $$
