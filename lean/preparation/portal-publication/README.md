# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sagan and Sundaram’s Question 2.5 on Divisible Partition Möbius Formulas

## Original statement

    Fix a positive integer $d$. For each positive integer $m$, let $o_m$ and $u_m$ be the Möbius numbers from bottom to top of the ordered and unordered $d$-divisible partition posets of $[dm]=\{1,\ldots,dm\}$. Each block is nonempty and its size is divisible by $d$. Ordered coarsening merges adjacent blocks, and unordered coarsening merges arbitrary blocks. Adjoin a fresh bottom to each poset.
    
    For a permutation $\pi$ of $[n]$, let $\operatorname{Des}(\pi)=\{i:1\le i<n,\ \pi_i>\pi_{i+1}\}$. Let $A_m$ and $B_m$ count permutations of $[dm]$ and $[dm-1]$, respectively, whose descent set is exactly $\{dj:1\le j<m\}$.
    
    Show that the two formula families imply each other for the same fixed $d$.
    $$
    \bigl(\forall m\ge 1,\ o_m=(-1)^m A_m\bigr)
    \quad\Longleftrightarrow\quad
    \bigl(\forall m\ge 1,\ u_m=(-1)^m B_m\bigr).
    $$

## Source or original work

    Bruce E. Sagan and Sheila Sundaram, Ordered set partition posets, arXiv:2506.23355v3, June 2026. Section Two, printed page nine and PDF page nine, Question Two dot Five and the paragraph immediately before it. The divisible partition order and the adjoined bottom are defined on printed pages two and three.

## Definitions and assumptions

    The block size $d$ is fixed on both sides and may be any positive integer. Each side ranges over all positive indices $m$. The empty permutation of $[0]$ has empty descent set.
