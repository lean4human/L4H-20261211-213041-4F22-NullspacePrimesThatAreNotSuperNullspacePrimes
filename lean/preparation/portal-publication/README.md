# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Which nullspace-primes are not super nullspace-primes?

## Original statement

    For every nullspace-prime integer $n$, is $n$ not super nullspace-prime if and only if there exists an integer $k\ge 1$ such that $n=2^{2k}-1$?

## Source or original work

    William F. Klostermeyer. Prime Nullspace Matrices and Even Dominating Sets. arXiv preprint, first version, 2026. Section Two, Question Three, page four.

## Definitions and assumptions

    A nullspace matrix is a nonzero $m\times n$ matrix with entries in $\{0,1\}$ such that each cell and its in-bounds neighbors immediately above, below, to the left, and to the right contain an even number of ones in total. A nullspace matrix is composite if it has at least one all-zero row or column.
    
    A positive integer $n$ is nullspace-prime if an $(n-1)\times(n-1)$ nullspace matrix exists and for every positive proper divisor $d$ of $n$, no $(d-1)\times(d-1)$ nullspace matrix exists. A positive integer $n$ is super nullspace-prime if an $(n-1)\times(n-1)$ nullspace matrix exists and no composite nullspace matrix of that size exists.
