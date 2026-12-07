module

public import Formal

/-!
# Solution to the Challenge

The theorems of `Challenge.lean`, proved.  Nothing is restated here: the development
declares each of them under the same name, with the statement and the definitions that
`scripts/make-challenge.py` copies into the challenge, and this module imports it.
`lake comparator` then checks that each name of `comparator.json` carries the same
statement in the two modules, that its proof uses no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, and that the kernel accepts it.
-/
