# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bhagat–Kulkarni–Larsson–Murali Conjecture 13 on adding a dominant subtraction move

## Original statement

    For a subtraction set $T$ and a heap of size $h$, let $O_T^{\mathrm{FvF}}(h)$ and $O_T^{\mathrm{AvA}}(h)$ denote the ordered pairs of equilibrium payoffs under the two conventions below. The first coordinate is the starting player's payoff and the second is the other player's payoff.
    
    Let $s_1,s_2,s_3$ be positive integers with $s_3<s_2<s_1$ and $s_1\ge 2s_2$. Set $S=\{s_3,s_2,s_1\}$ and $S'=\{s_3,s_2\}$. Does the following implication hold for every such triple?
    
    $$
    \bigl(\forall h\in\mathbb{N}_0,\ O_{S'}^{\mathrm{FvF}}(h)=O_{S'}^{\mathrm{AvA}}(h)\bigr)
    \;\Longrightarrow\;
    \bigl(\forall h\in\mathbb{N}_0,\ O_S^{\mathrm{FvF}}(h)=O_S^{\mathrm{AvA}}(h)\bigr).
    $$

## Source or original work

    Anjali Bhagat, Tanmay Kulkarni, Urban Larsson and Divya Murali, Tie-breaking in self interest cumulative subtraction games, arXiv version two, Section Four, page twelve, Conjecture Thirteen.

## Definitions and assumptions

    Two players alternate removing pebbles from a single heap. At a heap of size $h\in\mathbb{N}_0$, a legal move removes $s\in T$ pebbles with $1\le s\le h$. Each player's payoff is the total number of pebbles they remove. A position with no legal move has remaining payoffs $(0,0)$.
    
    Compute the payoff pair by backward induction. If the payoff pair at heap $h-s$, in the order of the next player and then the current player, is $(a,b)$, removing $s$ gives the candidate pair $(s+b,a)$ in current-player order. The mover first maximizes their own payoff. Among moves tied for that maximum, a friendly mover maximizes the other player's payoff and an antagonistic mover minimizes it. In $\mathrm{FvF}$ both players commit to the friendly rule throughout play. In $\mathrm{AvA}$ both commit to the antagonistic rule throughout play.
