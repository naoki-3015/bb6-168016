Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s33716 : 2340370562 + 2 <= 5380340922.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s25176 : 18723418 + 2 <= 18796508.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
