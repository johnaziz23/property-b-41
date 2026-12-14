# Can you beat me at the hat game?

You pick **40 groups of five people**. You can put the same person in as many groups as you like. You show me all the groups before I start.

I give each person one hat, red or blue. I win if every group contains both colours.

**I can always win.** Even if you pick the groups specifically to trip me up.

In November, a team in Shanghai reported that this works for **any 34 groups**. I wanted to see if we could get one more. Working with ChatGPT, I got to 35, then kept going until we reached 40.

<img src="media/property-b-41.gif" alt="Sam appears in two groups. Blue makes one group all blue; red makes the other all red. Changing Jo’s hat solves both. A single timeline shows the previous guarantee of 34 groups, then our steps from 35 to 40. Sam’s two hats illustrate how we counted failures to rule out an unbeatable list of 40." width="520">

[Watch the animation](media/property-b-41.gif) · [Follow Sam’s example at your own pace](HISTORY.md#two-hats-two-tries) · [Read the history](HISTORY.md#reading-the-numbers) · [Check the proof](VERIFICATION.md)

## Why the answer says 41

Mathematicians ask the question from the other player's point of view: how few groups of five could you pick to make me lose **whatever I do**? That minimum is called *m(5)*. A family of groups that I can colour successfully is said to have *Property B*.

Since 40 groups can never force a loss, **m(5) ≥ 41**. That means *at least* 41. It does not say 41 groups are enough. In 1969, [Abbott and Hanson](https://doi.org/10.4153/CMB-1969-107-x) showed that 51 can be enough. That puts the minimum somewhere from **41 to 51**, inclusive.

[Grill and Linzmayer](https://arxiv.org/abs/2403.05674) established a lower bound of 32. In November 2026, [Shuai Li’s team at Shanghai Innovation Institute](https://www.sii.edu.cn/2026/1113/c54a1358/page.htm) reported 35 in Table 2. Their bound guarantees a win for up to 34 groups. This proof extends that guarantee to 40.

## How the proof works

Suppose you could make me lose. If two people never appear together, we can treat them as one person: any winning hat assignment after the merge gives both original people the same hat. So a losing example would still be losing after the merge. Repeating this leaves at most 28 people, no matter how many you started with.

The second step counts how four groups can overlap. For a losing example, certain sums would have to be nonnegative. We found weights that make the combined score strictly negative for every overlap pattern after averaging over the ways to number the four groups. Those two facts cannot both hold.

[Read the argument](review/proof.md) · [See the Lean statement](PropertyB41/Core.lean) · [See the final theorem](PropertyB41/Finish41.lean)

## Check the result

The Lean theorem is `PropertyB41.lower_bound_41`. A [verification guide](VERIFICATION.md) explains the eight cases and the differences between the paper and Lean certificates at 24 and 25 points.

**Full check:** from a fresh copy with the [pinned Lean toolchain](lean-toolchain), run:

```sh
sh replay-lean.sh
```

Allow several hours. The script builds the final theorem, checks its assumptions and replays the modules. A plain `lake build` stops at an intermediate theorem. To resume an interrupted replay, rerun the script in the same directory.

**Arithmetic check only:** with Python 3.9+ and assertions enabled:

```sh
sh review/check.sh > actual.txt && cmp review/replay.txt actual.txt
```

This compares two implementations on 119,608 ordered patterns. It does not replace the Lean proof.

**Trust boundary:** the original build used Lean 4.36.0. Its [axiom report](final-axioms.txt) lists three standard Lean axioms and 138 compiler-backed `native_decide` checks. There are no proof placeholders. This relies on Lean’s compiler and runtime as well as its kernel. The [saved replay](final-replay.log) reused compiled modules; it was not an independent clean rebuild. This repository contains source, not those compiled modules.

## Authorship and review

John Aziz · 14 December 2026

I used ChatGPT and Codex throughout the research, including to develop arguments, search for weights, write code, formalise the proof in Lean and prepare the text. I also used Claude to check intermediate arguments and calculations. These checks are not external peer review.

I welcome independent rebuilds, counterexamples and corrections. Please include the commit, machine, Lean version and first failing command for any reproduction issue. For a mathematical objection, please identify the statement or proof step in question.
