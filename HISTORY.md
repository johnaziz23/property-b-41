# How many groups can I always get right?

You give me a list of groups of five. I see the whole list before I hand out the hats. Each person gets one hat, red or blue. To win, I need both colours in every group at the same time.

You can see the catch in the [animation](media/property-b-41.gif). Sam belongs to two groups. If I change his blue hat to red, I fix one group and ruin the other. Giving Jo a blue hat fixes both. What if you could arrange the groups so that **every** choice of hats goes wrong somewhere?

## Two hats, two tries

When Shuai Li’s team reported a guarantee for any 34 groups, I wanted to see whether I could get one more. With ChatGPT I got to 35. Then we tried 36, and kept going. The proof here covers all 40 in one go.

The animation shows one of the counting ideas. Imagine you’ve written down a list of 40 groups that beats me every time. Put Jo back in red. Leave everyone else’s hat alone except Sam’s.

* **Try blue.** Groups 1, 2 and 3 are mixed. Group 4 is all blue.
* **Try red.** Groups 1, 2 and 3 are still mixed. This time group 5 is all red.

Count a failure each time a group is all one colour. In the example, I tried twice and counted two failures. Subtract the number of tries: **2 − 2 = 0**. If your list really does beat me every time, each try costs me at least one failure. So that score can never be negative. A score of zero by itself proves nothing. We already know I can win this example by changing Jo’s hat.

Why look at four groups? Pick three that are mixed on both tries. To see where a failure could come from, put each of the other 37 groups next to those three, one at a time. Each time, we only need to know which people the four groups share.

The hard part was finding a way to add many tests together. We could count one test twice, another ten times, and so on. Adding up scores that are zero or higher still can’t give a negative number. But when we counted the same total by how the groups overlap, every pattern contributed a negative amount. That contradiction rules out an unbeatable list of 40.

The two tries illustrate the idea. The [full proof](review/proof.md#3-tests-that-fix-three-rows) counts whole sets of hat assignments, combines several kinds of test, and accounts for every way to order the four groups.

## Reading the numbers

The chart in the GIF counts groups I can **always get right**. Papers usually count the minimum number of groups you need to **force me to lose**, written *m(5)*. That's why a guarantee for 40 groups appears in the theorem as **at least 41**.

Here are selected milestones. The first two guarantees are applications of general arguments to groups of five. Dates refer to the papers or announcements linked below, not necessarily to the first time somebody calculated a particular number.

### 1961 · The two-colour question

[Paul Erdős and András Hajnal](https://doi.org/10.1007/BF02066676) studied which families of sets can be split into two colours so that every set contains both. Mathematicians call that *Property B*. The hats are my way of telling the story.

### 1963 · Any 15 groups

Give each person a hat by tossing a fair coin. For one group of five there are 32 equally likely outcomes. Only two lose: all red or all blue. That's a one-in-16 chance of spoiling the group.

Now take 15 groups. Even if each group spoils entirely different outcomes, together they spoil at most 15/16 of all the ways to hand out hats. If some outcomes spoil several groups at once, even better. At least one winning arrangement must exist. That's [Erdős’s counting argument](https://arxiv.org/pdf/2403.05674#page=1) applied to five.

### 1969 · One impossible list of 51

[H. L. Abbott and D. Hanson](https://doi.org/10.4153/CMB-1969-107-x) went in the other direction. They arranged **17 people in 51 groups** so that no assignment works. That doesn't mean every list of 51 loses. One impossible list is enough to put a ceiling on the answer.

### 1995 method · Any 27 groups

What if Sam and Jo never appear together? I can try treating them as one person. No group shrinks. If I win the smaller game, I give them both the same hat and win the original game too.

[Mark Goldberg and Hilton Russell](https://www.cs.rpi.edu/~goldberg/publications/m-of-4.pdf) studied groups of four. [Their 1995 paper](https://www.cs.rpi.edu/~goldberg/publications/papers-reversed.html) is the source of the method, not a claim that they announced a record for five. [Aglave and colleagues explain how it gives 27 for groups of five](https://arxiv.org/pdf/1602.00218v1#page=15). The same trick is the first step of my proof.

### 2016 · Any 28 groups

Remember how changing Sam’s hat could fix one group and spoil another? Those groups had just one person in common. [Sachin Aglave, V. A. Amarnath, Saswata Shannigrahi and Shwetank Singh](https://arxiv.org/pdf/1602.00218v1#page=15) used a bound involving the number of these one-person overlaps to settle the extra case. Their [journal article appeared in 2020](https://ajc.maths.uq.edu.au/pdf/76/ajc_v76_p073.pdf).

### 2024 · Any 31 groups

[Karl Grill and Daniel Linzmayer](https://arxiv.org/abs/2403.05674) analysed a way to change hats in random order. They took account of how many people there were and tracked particular people in the ordering. If the chance of the procedure failing is below 100%, some order works. That's enough for a proof.

### November 2026 · Any 34 groups

On 13 November, [Shuai Li’s team at Shanghai Innovation Institute, China](https://www.sii.edu.cn/2026/1113/c54a1358/page.htm) reported a lower bound of 35 in Table 2. One idea in their account: two things that each look terrible for the player when considered separately might be impossible to arrange together. Their announcement discusses Lean verification for a separate result about groups of size 12 and above.

### December 2026 · Any 40 groups

I worked with ChatGPT and Codex to check what would have to be true if you could make me lose with 40 groups.

1. **Shrink the game.** Keep merging people who never appear together. With 29 people left, each person would need to meet 28 others. They meet at most four per group, so they need at least seven appearances each. That's 203 places. The 40 groups have only 200. So at most 28 people can be left.
2. **Look at four groups at a time.** Number the groups 1 to 4. Sam might be in 1, 2 and 3; Mia might be in 2, 3 and 4. Forget their names and count how many people belong to each combination. There are 14,951 possible patterns for four distinct numbered groups of five.
3. **Make the numbers disagree.** We wrote down tests whose totals over the game would have to be zero or positive if I couldn't win. We searched for weights that combine those tests into a score. After averaging over the ways to number the four groups, every pattern scored below zero. Add up those negative scores and there's no way to get the required total.

We did the calculation for eight sizes, 21 to 28 people. Smaller games fit the first case by adding unused names. The [written proof](review/proof.md) gives the tests, and the [verification notes](VERIFICATION.md) explain what Lean checked and what the check relies on.

So you need **at least 41 groups** to beat every possible hat assignment. We also have the 51-group example. The proof here doesn't say which number between 41 and 51 is the first that works.
