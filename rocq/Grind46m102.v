Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s26463 : 145740940 + 2 <= 426248378.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
