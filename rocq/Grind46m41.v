Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s5084 : 6242457499 <= 9071400490.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s11228 : 18663329 <= 20102366.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
