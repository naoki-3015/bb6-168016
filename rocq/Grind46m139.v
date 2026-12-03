Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s30280 : 28401423 + 2 <= 129317144.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
