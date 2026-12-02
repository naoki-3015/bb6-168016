Require Import Arith Lia.
Require Import Grind44h.
Lemma P76s2247 : 44253683 + 1 <= 726590930.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
