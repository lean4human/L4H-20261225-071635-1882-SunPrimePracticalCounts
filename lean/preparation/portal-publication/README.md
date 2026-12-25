# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sun’s counts with prime and practical number restrictions

## Original statement

    Call a positive integer $m$ practical if every integer from $1$ through $m$ is a sum of distinct positive divisors of $m$. Let $D$ consist of $1$ and all odd primes. For $n\ge1$, let $a(n)$ count ordered quadruples $(p,q,r,s)$ with $p,q,r\in D$ and $s$ a positive integer such that $2s$ is practical and
    $$n=3\left(\frac{p-1}{2}\right)^4+\frac{(q-1)^2}{2}+\frac{(r-1)^2}{4}+s^2.$$
    
    For $1\le n\le100$ the counts, in order, are as follows.
    
    $(a(1),\ldots,a(10))=(1,1,1,3,3,2,4,3,3,6)$  
    $(a(11),\ldots,a(20))=(2,5,8,1,5,6,2,6,4,5)$  
    $(a(21),\ldots,a(30))=(6,4,5,3,4,5,3,6,4,2)$  
    $(a(31),\ldots,a(40))=(7,1,1,6,1,4,6,3,5,5)$  
    $(a(41),\ldots,a(50))=(3,5,4,3,7,2,5,6,2,4)$  
    $(a(51),\ldots,a(60))=(4,6,4,5,9,3,5,11,3,6)$  
    $(a(61),\ldots,a(70))=(8,2,10,4,4,11,6,8,5,9)$  
    $(a(71),\ldots,a(80))=(5,4,11,5,7,13,5,3,9,5)$  
    $(a(81),\ldots,a(90))=(5,11,7,10,13,8,9,8,7,15)$  
    $(a(91),\ldots,a(100))=(8,8,14,4,8,4,4,6,3,11)$

## Source or original work

    Zhi-Wei Sun supplied the counts and posed the questions. The positive practical number convention follows gblacher2, and eltociear separated the two conjectures. Smaran Reddy Damugatla reports finite existence checks for both conjectures.

## Definitions and assumptions

    Repetitions are allowed. The positions are distinguished. In particular $s=0$ is excluded, and $1$ is allowed independently at each of the first three positions.
